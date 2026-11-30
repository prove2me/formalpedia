-- Prove2me | solution 1 for GlobalTheory.SplitFlip.IsUnif.inv_mul_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:30.079877+00:00
-- url     : https://prove2.me/submissions/a565f10b-c38d-4ac8-ba40-dae44b915d39

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
namespace GlobalTheory.SplitFlip
namespace IsUnif
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) {x : k} (hx : x ∉ 𝒪[k]) : (ϖ : k)⁻¹ * x⁻¹ ∈ 𝒪[k] := by
  rw [Valuation.mem_integer_iff, not_le] at hx
  have h : valuation k x⁻¹ ≤ valuation k (ϖ : k) := by
    rw [hϖ, le_uniformizer_iff, map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  rw [Valuation.mem_integer_iff, map_mul, map_inv₀ _ (ϖ : k), inv_mul_le_iff₀ (zero_lt_iff.2 (by simp)), mul_one]
  exact h
end IsUnif
end GlobalTheory.SplitFlip
