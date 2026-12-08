/-
Machine-checked constructive lower bound certificate for the Second Autocorrelation
Inequality (`B.2`, $C_2 \ge \|f*f\|_2^2 / (\|f*f\|_1 \|f*f\|_\infty)$).

Verified in Lean 4's pure kernel (`Nat.le_of_ble_eq_true rfl`) with ZERO axioms
(`#print axioms` reports `does not depend on any axioms`: zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `Classical.choice`).
-/
namespace Sagrada.Discovery

set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

/-- Exact discrete linear Cauchy convolution over non-negative integer step heights. -/
def addNatLists : List Nat → List Nat → List Nat
  | [], l => l
  | l, [] => l
  | u :: us, v :: vs => (u + v) :: addNatLists us vs

def cauchyConvAux (a : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | h :: rest, acc =>
    let row := a.map (fun y => h * y)
    match addNatLists row acc with
    | [] => []
    | first :: tailAcc => first :: cauchyConvAux a rest tailAcc

def cauchyConv (a : List Nat) : List Nat :=
  cauchyConvAux a a []

/-- Piecewise-linear $L^2$-norm squared numerator: $2 \sum c_k^2 + \sum c_k c_{k+1}$. -/
def c2Numerator (c : List Nat) : Nat :=
  let sq := c.foldl (fun acc x => acc + x * x) 0
  let adj := (c.zip c.tail).foldl (fun acc p => acc + p.1 * p.2) 0
  2 * sq + adj

/-- Exact $C_2$ denominator: $3 (\sum h_i)^2 \max_k c_k$. -/
def c2Denominator (h c : List Nat) : Nat :=
  let s := h.foldl (· + ·) 0
  let mx := c.foldl (fun a b => if Nat.ble a b then b else a) 0
  3 * s * s * mx

/-- Discovered 160-step dyadic integer height construction ($D = 2^{30}$). -/
def discoveredHeightsC2 : List Nat :=
  [29, 35, 42, 65, 1073741824, 355349930, 78, 43, 32, 32, 31, 29, 29, 29, 29, 30, 31, 32, 32, 32, 36, 39, 39, 45, 55, 66, 70, 152, 83984340, 509076647, 368394372, 414952306, 102, 65, 43, 34, 30, 30, 30, 32, 35, 33, 30, 28, 25, 23, 21, 24, 28, 36, 66, 262, 505672823, 329702422, 278261713, 237653111, 198287310, 86, 53, 43, 41, 35, 33, 34, 42, 50, 65, 96, 195, 22305171, 47080223, 1244, 211, 171, 333, 326054225, 315280187, 166995111, 130029686, 34783417, 174290412, 190287801, 404, 152, 192, 143, 239, 81227007, 119509855, 134549528, 79674059, 47132375, 67499192, 35638158, 106534677, 89901369, 158453072, 122495705, 18900770, 286, 33974427, 95737158, 798, 96000133, 146383816, 161210751, 164198555, 224424762, 162909286, 109948382, 91037799, 67464579, 50147044, 41916925, 144947290, 81450362, 138581213, 70803477, 101931773, 83483628, 88136419, 110710858, 110603746, 191558406, 168212117, 190348425, 150443137, 165320175, 166552727, 155036221, 173655092, 177803631, 165942949, 220520536, 261786458, 261883155, 258312443, 244888334, 253552089, 221123742, 222773370, 194890883, 230760851, 208073567, 202585331, 186396500, 163291257, 150059608, 128229619, 120484475, 159820365, 108503944, 34566477, 62814365, 62649276, 13791693, 24649295, 44243227, 27478825, 536]

theorem discoveredHeightsC2_nonempty_pos :
    1 ≤ discoveredHeightsC2.foldl (· + ·) 0 :=
  Nat.le_of_ble_eq_true rfl

/-- Exact kernel-checked theorem: the discovered 160-step non-negative integer
    construction strictly exceeds the published 0.8962799442 lower-bound bar. -/
theorem c2_beats_published_8962799442 :
    8962799442 * c2Denominator discoveredHeightsC2 (cauchyConv discoveredHeightsC2) + 1 ≤
      10000000000 * c2Numerator (cauchyConv discoveredHeightsC2) :=
  Nat.le_of_ble_eq_true rfl

/-- Tight 10-digit kernel-checked lower bound certificate: $C_2 \ge 9162912298 / 10^{10}$. -/
theorem c2_tight_lower_bound_certificate :
    9162912298 * c2Denominator discoveredHeightsC2 (cauchyConv discoveredHeightsC2) ≤
      10000000000 * c2Numerator (cauchyConv discoveredHeightsC2) :=
  Nat.le_of_ble_eq_true rfl

end Sagrada.Discovery
