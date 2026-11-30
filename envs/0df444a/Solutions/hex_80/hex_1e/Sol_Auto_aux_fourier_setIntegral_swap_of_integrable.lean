-- Prove2me | solution 1 for Auto.aux_fourier_setIntegral_swap_of_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:57:49.157325+00:00
-- url     : https://prove2.me/submissions/ddbade82-f410-49d4-a0c6-bf4e986403fa

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_2a.hex_ea.Thm_Auto_aux_fourier_setIntegral_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (k : ℝ → V → ℂ) (a b : ℝ) (xi : V)
    (h : Integrable (fun q : ℝ × V => k q.1 q.2)
      ((volume.restrict (Set.Icc a b)).prod volume)) :
    FourierTransform.fourier (fun u : V => ∫ t in Set.Icc a b, k t u) xi =
      ∫ t in Set.Icc a b, FourierTransform.fourier (k t) xi := by
  let e : ℝ × V → ℂ := fun q =>
    Complex.exp (↑(-2 * Real.pi * ⟪q.2, xi⟫) * Complex.I)
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have he_bound : ∀ q : ℝ × V, ‖e q‖ ≤ (1 : ℝ) := by
    intro q
    rw [show e q = Complex.exp (((-2 * Real.pi * ⟪q.2, xi⟫ : ℝ) : ℂ) * Complex.I) by rfl,
      Complex.norm_exp]
    norm_num
  have hp : Integrable (fun q : ℝ × V => e q * k q.1 q.2) _ :=
    h.bdd_mul he.aestronglyMeasurable (ae_of_all _ he_bound)
  apply aux_fourier_setIntegral_swap k a b xi
  simpa [e, smul_eq_mul] using hp
end Auto
