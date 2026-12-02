-- Prove2me | solution 1 for GMCPBandit.Regret.meanFn_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:09:23.654502+00:00
-- url     : https://prove2.me/submissions/3ccda92d-e676-4b64-9c98-1c97ed42e94b

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (η : ℝ) : |meanFn ν g η| ≤ Rmax := by
  unfold meanFn
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hgnn : ∀ᵐ r ∂ν, 0 ≤ g r η := hae.mono fun r hr => (hglm.pos r hr η).le
  have hbd : ∀ᵐ r ∂ν, ‖r * g r η‖ ≤ Rmax * g r η := by
    filter_upwards [hae, hgnn] with r hr hg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hr) hg
  calc |∫ r, r * g r η ∂ν| = ‖∫ r, r * g r η ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ r, Rmax * g r η ∂ν := norm_integral_le_of_norm_le ((hglm.integrable η).const_mul Rmax) hbd
    _ = Rmax := by rw [integral_const_mul, hglm.normalized η, mul_one]

