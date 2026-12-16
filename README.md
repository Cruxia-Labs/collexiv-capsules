# collexiv-capsules

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-111111?style=flat-square)](LICENSE)
[![Format: .crux v2](https://img.shields.io/badge/Format-.crux_v2-EB0F10?style=flat-square)](https://cruxfile.org/)
[![Registry: collexiv.org](https://img.shields.io/badge/Registry-collexiv.org-111111?style=flat-square)](https://collexiv.org/)

Signed `.crux` study archives, `Lean 4` proof modules, and 270 pre-compiled git-history capsules for open-source repositories, mirrored at [collexiv.org](https://collexiv.org/).

Every study archive carries an Ed25519 signature, a DigiCert RSA-4096 RFC-3161 timestamp, and a Sigstore Rekor inclusion proof so you can verify it offline with network sockets disabled.

## Verify offline

```bash
# 1. Pull and verify an episode capsule with sockets blocked
uvx --from onesesh 1sesh pull ./capsules/exp-p2.crux.tar.gz
uvx --from onesesh 1sesh verify .1sesh/capsules/exp-p2.crux --require-tsa

# 2. Verify a Rekor-anchored study archive directly
uvx --from onesesh 1sesh verify ./studies/reactor-erdos-asymmetric.crux.tar.gz --require-tsa --require-rekor

# 3. Or drag any archive into https://cruxfile.org/ (client-side WebCrypto, zero upload)
```

## What is in this repository

| Directory | Contents | Notes |
| :--- | :--- | :--- |
| **`capsules/`** | 11 foundational `.crux` episodes | Causal-memory and router experiments, including 2 documented negative-result (`MAPPED CLIFF`) episodes; full index in [`REGISTRY_DOSSIER.md`](REGISTRY_DOSSIER.md). |
| **`studies/`** | 24 Rekor-anchored study archives | Combinatorics bounds, `H100` Triton kernel benchmarks, Z3 bit-vector equivalence certificates, and negative holdouts (table below). |
| **`repos/`** | 270 OSS repository timelines | Compact (`~22 KiB`) `.crux` decision and retraction histories (`vLLM`, `PyTorch`, `TorchAO`, `FlashAttention`, `Triton`, `FlashInfer`, `MLX`, `Liger-Kernel`, `Unsloth`, `gsplat`, `SGLang`, `Modal`, `uv`, `ruff`) mountable via `1sesh mcp`. |
| **`formal/`** | `Lean 4` proof source files | Machine-checked proofs (`0` `sorry`) covering autocorrelation, Erdős/Sidon bounds, 4-slope Kakeya, `[[30, 4, 6]]` quantum LDPC distance, and `12-AND` S-boxes. |
| **`forensics/` & `collisions/`** | 4 harness audits + 12 paper comparisons | Evaluation-harness defect capsules (`camel`, `qwen-agent`, `smolagents`) and 12 small-`N` cross-paper reproduction checks. |

## Study archive index (`studies/`)

| Topic | Archive & Sigstore Rekor ID | Recorded Result |
| :--- | :--- | :--- |
| **Signed 3rd Autocorrelation (Problem 4)** | `reactor-overnight-math-records.crux.tar.gz` (`#4295130092`)<br>`reactor-world-record-blitz.crux.tar.gz` (`#4296345603`) | `1.455237` (vs. *AlphaEvolve* 2025 `1.455643`), plus `M = 254 / 256` zero-axiom `Lean 4` certificates (`1.459189`). |
| **4-Slope Arithmetic Kakeya (Problem 30)** | `reactor-kakeya-ring-records.crux.tar.gz` (`#4297005558`) | `1.674734` (vs. *AlphaEvolve* 2025 `1.668`) via a 24-atom 2-adic parity construction, plus a 15-atom `Lean 4` lower bound (`> 1.673`). |
| **Erdős 1955 Overlap & Sidon `C_1`** | `reactor-erdos-sidon-records.crux.tar.gz` (`#4297269696`)<br>`reactor-erdos-asymmetric.crux.tar.gz` (`#4297872361`) | `Sidon C_1 <= 1.509492 < 1.50992` (`Lean 4`); asymmetric overlap `0.380885 < 0.380924` at `M = 512` and `0.380888` at `M = 256` (`Lean 4`). |
| **Difference Bases & `C_2`** | `reactor-discrete-combinatorics-deep.crux.tar.gz` (`#4296086395`) | `216² / 17667 = 2.640856 < 2.657152` (Golay 1972, `Lean 4`) and `C_2 >= 0.916291` at `M = 160` (`Lean 4`). |
| **H100 Kernels & OSS Forensics** | `reactor-h100-kernel.crux.tar.gz` (`#4293832470`)<br>`forensic-production-kernels.crux.tar.gz` (`#4295889996`) | `152K` Softcap CE (`0.408 ms`), `16K` GQA (`0.388 ms`, `7.67×` vs. `torch.compile`), and 4 upstream PRs on `linkedin/Liger-Kernel` (`#1803–#1806`). |
| **Systems & Logic Studies (`O1–O6`)** | `reactor-quantum-ldpc-codes` (`#4299563318`), `reactor-cegis-superoptimizer` (`#4299573865`), `reactor-consensus-lease` (`#4299626708`), `reactor-crypto-bitsliced-sbox` (`#4299748651`) | `[[30, 4, 6]]` CSS qLDPC (exhaustive weight-`<=5` check; null Gross Code holdout documented), Z3-verified `simdjson` & Goldilocks sequences, quorum-lease fault simulation (`0 / 250` stale reads), and `12-AND` bijective S-box. |

---

Related tools: [`onesesh`](https://github.com/Cruxia-Labs/onesesh) · [`er1-spec`](https://github.com/Cruxia-Labs/er1-spec) · [`cruxia`](https://github.com/Cruxia-Labs/cruxia) · [`sagrada-linter`](https://github.com/Cruxia-Labs/sagrada-linter) · [`campanile`](https://github.com/Cruxia-Labs/campanile) · [`buto`](https://github.com/Cruxia-Labs/buto)

Licensed under **Apache-2.0**.
