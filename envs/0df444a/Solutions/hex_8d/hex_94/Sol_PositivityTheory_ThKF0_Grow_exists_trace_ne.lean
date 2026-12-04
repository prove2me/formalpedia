-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.exists_trace_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:28.674888+00:00
-- url     : https://prove2.me/submissions/fabc7700-682b-4923-a06b-6d95a1eccb58

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_a3.hex_19.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowTr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix Classical
open NumberField
namespace PositivityTheory.ThKF0.Grow
theorem _root_.solution {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (hx : x ≠ 0) :
    ∃ y, Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (x * y) ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y : mixedEmbedding.mixedSpace F, x * y * x = x :=
    ⟨(fun w => (x.1 w)⁻¹, fun w => (x.2 w)⁻¹), Prod.ext (funext fun w => mul_inv_mul_cancel (x.1 w))
      (funext fun w => mul_inv_mul_cancel (x.2 w))⟩
  refine ⟨y, fun h => hx ?_⟩
  have hi : IsIdempotentElem (LinearMap.mulLeft ℝ (x * y)) := by
    refine LinearMap.ext fun z => ?_
    change x * y * (x * y * z) = x * y * z
    rw [← mul_assoc, ← mul_assoc, hy]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have h0 : LinearMap.trace ℝ _ (LinearMap.mulLeft ℝ (x * y)) = 0 := h
  rw [h0] at ht
  have hr : LinearMap.range (LinearMap.mulLeft ℝ (x * y)) = ⊥ :=
    Submodule.finrank_eq_zero.1 (by exact_mod_cast ht.symm)
  have : x * y * x = 0 := LinearMap.congr_fun (LinearMap.range_eq_bot.1 hr) x
  rwa [hy] at this
end PositivityTheory.ThKF0.Grow
