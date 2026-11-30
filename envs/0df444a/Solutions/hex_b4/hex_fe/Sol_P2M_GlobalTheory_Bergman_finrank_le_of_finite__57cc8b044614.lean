-- Prove2me | solution 1 for P2M_GlobalTheory_Bergman_finrank_le_of_finite__57cc8b044614
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:07:56.419092+00:00
-- url     : https://prove2.me/submissions/44e4dbce-5b76-43ba-a7d9-d6d531deaecb

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
import Theorems.hex_73.hex_6e.Thm_GlobalTheory_Bergman_sum_norm_sq_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.Bergman
theorem _root_.solution [IsFiniteMeasure μ] [FiniteDimensional ℂ V]
    [∀ x, FiniteDimensional ℂ (E x)] {r : ℕ} (hr : ∀ x, finrank ℂ (E x) ≤ r)
    (l : ∀ x, V →ₗ[ℂ] E x) (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hnorm : ∀ f, ‖f‖ ^ 2 = ∫ x, ‖l x f‖ ^ 2 ∂μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f x, ‖l x f‖ ^ 2 ≤ C * ‖f‖ ^ 2) :
    (finrank ℂ V : ℝ) ≤ r * C * μ.real Set.univ := by
  rw [← integral_sum_eq_finrank' l hint hnorm (stdOrthonormalBasis ℂ V)]
  calc _ ≤ ∫ _x, (r * C : ℝ) ∂μ := by
        refine integral_mono (integrable_finset_sum _ fun i _ => hint _) (integrable_const _) ?_
        intro x
        refine (sum_norm_sq_le _ (l x) hC fun f => h f x).trans ?_
        have : (finrank ℂ (E x) : ℝ) ≤ r := by exact_mod_cast hr x
        exact mul_le_mul_of_nonneg_right this hC
    _ = _ := by simp [mul_comm]
end GlobalTheory.Bergman
