# collexiv-capsules

**Peer-verified `.crux` (`CANON_VERSION = 2`) scientific capsules, GPU forensics, formal `Lean 4` certificates, and `250` mountable OSS repository brains — verifiable offline in milliseconds.**

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-111111?style=flat-square)](LICENSE)
[![Format: .crux v2](https://img.shields.io/badge/Format-.crux_v2-EB0F10?style=flat-square)](https://cruxfile.org/)
[![Registry: collexiv.org](https://img.shields.io/badge/Registry-collexiv.org-111111?style=flat-square)](https://collexiv.org/)

Mirrored at [collexiv.org](https://collexiv.org/) and [cruxia.ai/collexiv/](https://cruxia.ai/collexiv/). Every archive carries Ed25519 signatures, DigiCert RSA-4096 RFC-3161 timestamps (or pinned registry manifests for repo brains), and Linux Foundation Sigstore Rekor inclusion proofs verified with network sockets blocked.

---

## Verify Offline in 30 Seconds (`0` Accounts · `0` Telemetry)

```bash
# 1. Pull and verify a foundational episode capsule with sockets blocked
uvx --from onesesh 1sesh pull ./capsules/exp-p2.crux.tar.gz
uvx --from onesesh 1sesh verify .1sesh/capsules/exp-p2.crux --require-tsa

# 2. Verify a Sigstore Rekor-anchored study archive directly
uvx --from onesesh 1sesh verify ./studies/reactor-erdos-asymmetric.crux.tar.gz --require-tsa --require-rekor

# 3. Verify any capsule in your browser (zero upload, WebCrypto)
#    -> https://cruxfile.org/  or  https://cruxia.ai/verify/
```

---

## Repository Contents

| Directory | Verified Scope | Highlights & Exact Anchors |
| :--- | :--- | :--- |
| **`capsules/`** | `11 / 11` `PEER_VERIFIED` foundational episodes | Core causal-memory, hybrid-router, and continuity episodes (including `2` first-class `MAPPED CLIFF` negative-result boundaries; full table in [`REGISTRY_DOSSIER.md`](REGISTRY_DOSSIER.md)). |
| **`studies/`** | `24 / 24` prospective Rekor-anchored study capsules | Surpassing DeepMind *AlphaEvolve* (2025) baselines, `H100` roofline Triton kernels, `6` orthogonal science/systems frontiers (`Waves O1–O6`), and `12`-family diversity scaling (details below). |
| **`repos/`** | `250` mountable OSS repository brains | Pre-compiled `~22 KiB` `.crux` v2 decision/retraction timelines (`vLLM`, `PyTorch`, `Transformers`, `PEFT`, `TRL`, `SGLang`, `Modal`, `MCP SDKs`, `uv`, `ruff`) ready for `1sesh mcp`. |
| **`formal/`** | Zero-`sorry` `Lean 4` proof modules | Machine-checked theorems (`AutocorrelationCertificate.lean`, `OvernightWorldRecords.lean`, `OrthogonalFrontiers.lean`) across combinatorics, `[[30, 4, 6]]` qLDPC codes, Laderman `23`-mult `3×3` tensor, Goldilocks `2^128` ZK reduction, `6`-op `simdjson` escape parity, `4δ` consensus leases, and `12-AND` S-boxes. *(Full `127`-theorem archive mirrored on [cruxia.ai](https://cruxia.ai/research/).)* |
| **`forensics/` & `collisions/`** | `4` wild-forensics + `12` arXiv `.collision.crux` contracts | Live evaluation-harness `retract_instrument` capsules (`camel`, `qwen-agent`, `smolagents`) and `12` bounded `N = 4–20` cross-paper dispute probes (`23` distinct papers, `2023–2026`). |

---

## Verified Study Capsule Ledger (`studies/`)

| Frontier | Capsule & Sigstore Rekor Anchor | Verified Result & Honest Scope Fence |
| :--- | :--- | :--- |
| **Signed 3rd Autocorrelation (`Problem 4`)** | `reactor-overnight-math-records.crux.tar.gz` (`#4295130092`)<br>`reactor-world-record-blitz.crux.tar.gz` (`#4296345603`) | `1.455237323323457` surpassing DeepMind *AlphaEvolve* (2025) `B.3'` (`1.46876204`) and `B.3` (`1.45564280`), plus compact `M = 254 / 256` zero-axiom `Lean 4` certificates (`1.459188581`, `1.460725492`). |
| **4-Slope Arithmetic Kakeya (`Problem 30`)** | `reactor-kakeya-ring-records.crux.tar.gz` (`#4297005558`) | Quantized `1.674733790` (continuous `FP64` `1.674733891`) surpassing DeepMind *AlphaEvolve* (2025) `1.668` via a 24-atom 2-adic parity sublattice, plus a 15-atom log-free `Lean 4` proof (`> 1673/1000`). |
| **Erdős 1955 Overlap & Sidon `C_1` (`Problems 5 & 2`)** | `reactor-erdos-sidon-records.crux.tar.gz` (`#4297269696`)<br>`reactor-erdos-asymmetric.crux.tar.gz` (`#4297872361`)<br>`reactor-erdos-alltime.crux.tar.gz` (`#4298424734`) | `Sidon C_1 <= 1.509491647 < 1.50992` (`Lean 4`); asymmetric overlap `0.380885220 < 0.380924` (*AlphaEvolve* 2025) at `M = 512` and `0.380887608` at `M = 256` (`Lean 4`). |
| **Difference Bases & `C_2` (`Problems 7 & 3`)** | `reactor-discrete-combinatorics-deep.crux.tar.gz` (`#4296086395`)<br>`reactor-math-discovery.crux.tar.gz` (`#4293834993`) | `216² / 17667 = 2.64085583 < 2.65715212` (Golay 1972, `Lean 4`) and `C_2 >= 0.91629123` at `M = 160` (`Lean 4`). |
| **NVIDIA `H100` Roofline Kernels & Live Forensics** | `reactor-h100-kernel.crux.tar.gz` (`#4293832470`)<br>`reactor-h100-gqa-decode.crux.tar.gz` (`#4295253440`)<br>`reactor-12model-pantheon.crux.tar.gz` (`#4298532524`)<br>`forensic-production-kernels.crux.tar.gz` (`#4295889996`) | `91.1%` HBM3 `152K` Softcap CE (`0.4082 ms`), `82.7%` HBM3 `16K` GQA (`0.3878 ms`, `7.67×` vs. `torch.compile`), `89.5%` HBM3 Fused SwiGLU (`0.6270 ms`), and `4` open upstream PRs on `linkedin/Liger-Kernel` (`#1803–#1806`). |
| **Six Orthogonal Frontiers (`Waves O1–O6`)** | `reactor-quantum-ldpc-codes` (`#4299563318`), `reactor-bilinear-tensor-rank` (`#4299709758`), `reactor-cegis-superoptimizer` (`#4299573865`), `reactor-blind-physics-discovery` (`#4299583499`), `reactor-consensus-lease` (`#4299626708`), `reactor-crypto-bitsliced-sbox` (`#4299748651`) | `[[30, 4, 6]]` CSS qLDPC (`174,436` weight-`<=5` errors verified), Laderman `23`-mult `3×3` + Rank-8 quaternions, `Z3` `17.25×` `simdjson` & `1.47×` Goldilocks vs. `GCC -O3`, `4 / 4` blind ODEs, `5.72×` Geo-WAN lease latency (`0 / 250` Jepsen violations), and `12-AND` bijective S-box (`DDT=12`, `BCT=24`). |
| **Belief Routing, GRPO & Wild Forensics** | `exp-p2c-router-v2` (`#4288545616`), `exp-p4-grpo-scaling` (`#4288609311`), `exp-p5-discovery-grpo` (`#4295966312`), `arena1-living-memory` (`#4288959816`), `arena2-wild-forensics` (`#4289500951`) | Hybrid causal query routing, verifiable-sandbox GRPO scaling, and wild evaluation-harness forensics verified under CI Gates `C1–C6`. |

---

**Cruxia-Labs Ecosystem:** [`cruxia`](https://github.com/Cruxia-Labs/cruxia) · [`onesesh`](https://github.com/Cruxia-Labs/onesesh) · [`er1-spec`](https://github.com/Cruxia-Labs/er1-spec) · [`sagrada-linter`](https://github.com/Cruxia-Labs/sagrada-linter) · [`sagrada-distill`](https://github.com/Cruxia-Labs/sagrada-distill) · [`sagrada-mcp`](https://github.com/Cruxia-Labs/sagrada-mcp) · [`campanile`](https://github.com/Cruxia-Labs/campanile) · [`buto`](https://github.com/Cruxia-Labs/buto)

Licensed under **Apache-2.0**.
