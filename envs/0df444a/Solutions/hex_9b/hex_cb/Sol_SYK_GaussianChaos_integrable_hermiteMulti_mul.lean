-- Prove2me | solution 1 for SYK.GaussianChaos.integrable_hermiteMulti_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:49.896683+00:00
-- url     : https://prove2.me/submissions/d6554518-e457-4455-a82a-43b396adafb7

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Theorems.hex_11.hex_4a.Thm_SYK_GaussianChaos_gaussianCouplings_eq_pi
public import Theorems.hex_d5.hex_e7.Thm_SYK_GaussianChaos_continuous_hermiteMulti
public import Theorems.hex_12.hex_1c.Thm_SYK_GaussianChaos_hermiteMulti_exp_bound
public import Theorems.hex_bf.hex_7a.Thm_SYK_GaussianChaos_integrable_hermiteMulti_mul_of_expGrowth


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α β : ι → ℕ) :
    Integrable (fun g => hermiteMulti α g * hermiteMulti β g)
      (gaussianCouplings ι) := by
  classical
  obtain ⟨C, c, hC, hc, hb⟩ := hermiteMulti_exp_bound β
  let D := max C c
  have hD : 0 ≤ D := hC.trans (le_max_left C c)
  have hbound : ∀ g : ι → ℝ,
      |hermiteMulti β g| ≤
        D * Real.exp (D * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
    intro g
    have hExp : Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) ≤
        Real.exp (D * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (le_max_right C c) (norm_nonneg _)
    calc
      |hermiteMulti β g| ≤
          C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := hb g
      _ ≤ D * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) :=
          mul_le_mul_of_nonneg_right (le_max_left C c) (Real.exp_nonneg _)
      _ ≤ D * Real.exp (D * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) :=
          mul_le_mul_of_nonneg_left hExp hD
  simpa only [gaussianCouplings_eq_pi] using
    integrable_hermiteMulti_mul_of_expGrowth α (continuous_hermiteMulti β) D hD hbound
end SYK.GaussianChaos
