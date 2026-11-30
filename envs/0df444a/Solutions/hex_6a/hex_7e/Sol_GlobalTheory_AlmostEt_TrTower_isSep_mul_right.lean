-- Prove2me | solution 1 for GlobalTheory.AlmostEt.TrTower.isSep_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:59:26.289545+00:00
-- url     : https://prove2.me/submissions/d54f474f-2ed7-407e-999f-ccb83d91dbb7

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedProperties
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumMulCosetRepresentativeTraceEqStatement
import Definitions.hex_16.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixerStatement
import Definitions.hex_99.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTowerUnionAdjoinOfGaloisFixedStatement
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.TrTower
variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L]
namespace GlobalTheory.AlmostEt.TrTower
theorem _root_.solution {v : Valuation L ℝ≥0} {N : Subgroup G} {n : ℕ} {a b : Fin n → L} {c : L}
    (h : IsSep v N a b c) {d : L} (hd : d ∈ Fix L N) (hdv : v d ≤ 1) (hcd : v (c * d) ≤ 1) :
    IsSep v N (fun i => a i * d) b (c * d) where
  a_mem i := mul_mem (h.a_mem i) hd
  b_mem := h.b_mem
  c_mem := mul_mem h.c_mem hd
  a_le i := by rw [map_mul]; exact mul_le_one' (h.a_le i) hdv
  b_le := h.b_le
  c_le := hcd
  sum_in σ hσ := by
    simp_rw [mul_right_comm _ d]; rw [← Finset.sum_mul, h.sum_in σ hσ]
  sum_out σ hσ := by
    simp_rw [mul_right_comm _ d]; rw [← Finset.sum_mul, h.sum_out σ hσ, zero_mul]
end GlobalTheory.AlmostEt.TrTower
