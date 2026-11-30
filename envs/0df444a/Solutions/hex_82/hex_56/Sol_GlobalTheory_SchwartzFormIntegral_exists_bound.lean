-- Prove2me | solution 1 for GlobalTheory.SchwartzFormIntegral.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:51.102949+00:00
-- url     : https://prove2.me/submissions/65790f19-628a-4c07-b0b5-c5146fff1a34

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds
import Theorems.hex_06.hex_14.Thm_GlobalTheory_SchwartzFormIntegral_seminorm_le_norm_weightedDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
namespace GlobalTheory.SchwartzFormIntegral
theorem _root_.solution (T : SchwartzMap D ℂ →L[ℂ] ℂ) :
    ∃ (N : ℕ) (C : ℝ), ∀ φ, ‖T φ‖ ≤ C * ‖embLin N φ‖ := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ D ℂ)
    ((normSeminorm ℂ ℂ).comp T.toLinearMap) (T.continuous.norm)
  refine ⟨s.sup (fun p => max p.1 p.2), C, fun φ => ?_⟩
  refine (hC φ).trans ?_
  change (C : ℝ) * _ ≤ _
  refine mul_le_mul_of_nonneg_left ?_ C.2
  refine Seminorm.finset_sup_apply_le (norm_nonneg _) fun p hp => ?_
  have hle : max p.1 p.2 ≤ s.sup (fun p => max p.1 p.2) :=
    Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  refine (seminorm_le_norm_weightedDeriv p.1 p.2 φ).trans ?_
  exact (norm_le_pi_norm (embLin (s.sup (fun p => max p.1 p.2)) φ ⟨p.1, by omega⟩)
    ⟨p.2, by omega⟩).trans (norm_le_pi_norm _ _)
end GlobalTheory.SchwartzFormIntegral
