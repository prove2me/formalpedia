-- Prove2me | solution 1 for SYK.GaussianChaos.integrable_hermiteMulti_mul_of_expGrowth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:36.328065+00:00
-- url     : https://prove2.me/submissions/b02efed8-8dfd-4f4b-b85c-08b00ea85f1c

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_04.hex_77.Thm_SYK_GaussianChaos_integrable_of_euclidean_expBound
public import Theorems.hex_d5.hex_e7.Thm_SYK_GaussianChaos_continuous_hermiteMulti
public import Theorems.hex_12.hex_1c.Thm_SYK_GaussianChaos_hermiteMulti_exp_bound

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hfb : ∀ g, |f g| ≤
      Cf * Real.exp (Cf * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable (fun g => hermiteMulti α g * f g)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  obtain ⟨Ch, ch, hCh, hch, hhb⟩ := hermiteMulti_exp_bound α
  have hb : ∀ g, |hermiteMulti α g * f g| ≤
      (Ch * Cf) * Real.exp ((ch + Cf) *
        ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
    intro g
    rw [abs_mul]
    calc
      |hermiteMulti α g| * |f g| ≤
          (Ch * Real.exp (ch * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) *
            (Cf * Real.exp (Cf * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :=
        mul_le_mul (hhb g) (hfb g) (abs_nonneg _) (by positivity)
      _ = (Ch * Cf) * Real.exp ((ch + Cf) *
          ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
        rw [add_mul, Real.exp_add]
        ring
  exact integrable_of_euclidean_expBound _ ((continuous_hermiteMulti α).mul hf)
    (Ch * Cf) (ch + Cf) (by positivity) (by positivity) hb
end SYK.GaussianChaos
