-- Prove2me | solution 1 for UnitaryProducts.Prose.jrsFunctional_mono_band_size
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:00.593707+00:00
-- url     : https://prove2.me/submissions/695ca7fb-cb87-4b87-8cda-fc99d33a797b

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n)
    {u v g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hu0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ u s)
    (hv0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ v s)
    (hg0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g s) :
    jrsFunctional m u v g ≤ jrsFunctional n u v g := by
  have hn : 0 ≤ n := hm.trans hmn
  have hc : ∀ a : ℝ, ContinuousOn
      (fun s ↦ a * v s / g s ^ 2 + 7 * a * Real.sqrt a * u s ^ 2 / g s ^ 3)
      (Icc 0 1) := fun a ↦
    ((continuousOn_const.mul hv).div (hg.pow 2)
      (fun s hs ↦ pow_ne_zero _ (hg0 s hs).ne')).add
      ((continuousOn_const.mul (hu.pow 2)).div (hg.pow 3)
        (fun s hs ↦ pow_ne_zero _ (hg0 s hs).ne'))
  have hcoef : 7 * m * Real.sqrt m ≤ 7 * n * Real.sqrt n :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmn (by norm_num))
      (Real.sqrt_le_sqrt hmn) (Real.sqrt_nonneg _) (by positivity)
  unfold jrsFunctional
  apply add_le_add
  · apply add_le_add
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmn (hu0 0 ⟨le_rfl, zero_le_one⟩)) (sq_nonneg _)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmn (hu0 1 ⟨zero_le_one, le_rfl⟩)) (sq_nonneg _)
  · refine intervalIntegral.integral_mono_on zero_le_one
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hc m))
      (ContinuousOn.intervalIntegrable_of_Icc zero_le_one (hc n)) fun s hs ↦ add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmn (hv0 s hs))
        (sq_nonneg _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
        (pow_nonneg (hg0 s hs).le _))
end UnitaryProducts.Prose
