-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.so_sum_sq_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:17:31.193379+00:00
-- url     : https://prove2.me/submissions/3c2a68ee-8bdc-484b-be2e-873c64a7a34c

import Definitions.hex_c9.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitC
import Definitions.hex_33.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitOA
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_I2_so_prod_norm
import Theorems.hex_9c.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_I2_so_norm_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution [IsCMField E] (w : E) (hw0 : w ≠ 0)
    (hw : ∀ y : 𝓞 E, ∃ n : ℤ, Algebra.trace ℚ E (w * y) = n) :
    2 ≤ PT.rd E ^ 2 * ∑ σ : E →+* ℂ, ‖σ w‖ ^ 2 := by
  haveI := NumberField.IsCMField.isTotallyComplex E
  have hcard : (Finset.univ : Finset (E →+* ℂ)).card = Module.finrank ℚ E := by
    rw [Finset.card_univ, NumberField.Embeddings.card]
  have hn2 : 2 ≤ Module.finrank ℚ E := by
    have h1 := NumberField.IsTotallyComplex.finrank E
    have h2 : 0 < Module.finrank ℚ E := Module.finrank_pos
    omega
  have hnR : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast (by omega : 0 < Module.finrank ℚ E)
  have hwt : ∑ _σ ∈ (Finset.univ : Finset (E →+* ℂ)), (1 / (Module.finrank ℚ E : ℝ)) = 1 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp
  have amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (Module.finrank ℚ E : ℝ))
    (fun σ : E →+* ℂ => ‖σ w‖ ^ 2) (fun _ _ => by positivity) hwt (fun _ _ => by positivity)
  rw [Real.finset_prod_rpow Finset.univ (fun σ : E →+* ℂ => ‖σ w‖ ^ 2) (fun _ _ => by positivity),
    Finset.prod_pow, so_prod_norm, ← Finset.mul_sum] at amgm
  have hX : 0 ≤ |(Algebra.norm ℚ w : ℝ)| := abs_nonneg _
  have hY : 0 ≤ |(discr E : ℝ)| := abs_nonneg _
  have key : (1 : ℝ) ≤ |(Algebra.norm ℚ w : ℝ)| * |(discr E : ℝ)| := by
    have h := so_norm_ge w hw0 hw
    exact_mod_cast h
  have hrd : PT.rd E ^ 2 = (|(discr E : ℝ)| ^ 2) ^ (1 / (Module.finrank ℚ E : ℝ)) := by
    unfold PT.rd
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (|(discr E : ℝ)|) 2, ← Real.rpow_mul hY,
      ← Real.rpow_mul hY, mul_comm]
  have hprodge : 1 ≤ (|(discr E : ℝ)| ^ 2) ^ (1 / (Module.finrank ℚ E : ℝ)) *
      (|(Algebra.norm ℚ w : ℝ)| ^ 2) ^ (1 / (Module.finrank ℚ E : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.one_le_rpow _ (by positivity)
    nlinarith [key, mul_nonneg hX hY]
  have hS : (Module.finrank ℚ E : ℝ) * (|(Algebra.norm ℚ w : ℝ)| ^ 2) ^ (1 / (Module.finrank ℚ E : ℝ)) ≤
      ∑ σ : E →+* ℂ, ‖σ w‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left amgm hnR.le
    rwa [← mul_assoc, mul_one_div_cancel hnR.ne', one_mul] at h
  calc (2 : ℝ) ≤ (Module.finrank ℚ E : ℝ) := by exact_mod_cast hn2
    _ ≤ (Module.finrank ℚ E : ℝ) * ((|(discr E : ℝ)| ^ 2) ^ (1 / (Module.finrank ℚ E : ℝ)) *
        (|(Algebra.norm ℚ w : ℝ)| ^ 2) ^ (1 / (Module.finrank ℚ E : ℝ))) := le_mul_of_one_le_right hnR.le hprodge
    _ = PT.rd E ^ 2 * ((Module.finrank ℚ E : ℝ) *
        (|(Algebra.norm ℚ w : ℝ)| ^ 2) ^ (1 / (Module.finrank ℚ E : ℝ))) := by rw [hrd]; ring
    _ ≤ PT.rd E ^ 2 * ∑ σ : E →+* ℂ, ‖σ w‖ ^ 2 := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
end ReciprocityTheory.ChartRestriction.G.I2
