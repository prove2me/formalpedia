-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_diffOp_pdT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:02:58.150302+00:00
-- url     : https://prove2.me/submissions/1f47c73b-3054-440f-92b9-a265166219f9

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_e5.hex_33.Thm_GroundTheory_Automorphic_Sobolev_diffOp_pdT_eq
import Theorems.hex_56.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pderiv
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_fd.hex_f5.Thm_GroundTheory_Automorphic_Sobolev_hsD_pderiv_le
import Theorems.hex_98.hex_d1.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_pdT_mul_sub_le
import Theorems.hex_7e.hex_e8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_mono
import Theorems.hex_4c.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (pdT I u) x‖ ^ 2) ≤
      ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * hsD (mabs α + ij.2) u x := by
  calc Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (pdT I u) x‖ ^ 2)
      ≤ Real.sqrt (∑ I : Fin k → Fin n, (∑ α ∈ A,
          ‖pdT I (fun y ↦ a α y * pderiv α u y) x - a α x * pdT I (pderiv α u) x‖) ^ 2) := by
        refine sqrt_sum_sq_mono fun I ↦ ⟨norm_nonneg _, ?_⟩
        rw [diffOp_pdT_eq ha hu hU hPu I hx]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [norm_sub_rev]
    _ ≤ ∑ α ∈ A, Real.sqrt (∑ I : Fin k → Fin n,
          ‖pdT I (fun y ↦ a α y * pderiv α u y) x - a α x * pdT I (pderiv α u) x‖ ^ 2) :=
        sqrt_sum_sq_sum_le _ _
    _ ≤ ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
          (k.choose ij.1 : ℝ) * hsD ij.1 (a α) x * hsD ij.2 (pderiv α u) x := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        exact sqrt_sum_pdT_mul_sub_le (ha α hα) (contDiff_pderiv hu α) k x
    _ ≤ _ := by
        refine Finset.sum_le_sum fun α hα ↦ Finset.sum_le_sum fun ij _ ↦ ?_
        have h1 := hcoef α hα x hx ij.1
        have h2 := hsD_pderiv_le hu α ij.2 x
        have := hsD_nonneg ij.2 (pderiv α u) x
        have := hsD_nonneg ij.1 (a α) x
        calc (k.choose ij.1 : ℝ) * hsD ij.1 (a α) x * hsD ij.2 (pderiv α u) x
            ≤ (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) *
                hsD (mabs α + ij.2) u x := by gcongr
end GroundTheory.Automorphic.Sobolev
