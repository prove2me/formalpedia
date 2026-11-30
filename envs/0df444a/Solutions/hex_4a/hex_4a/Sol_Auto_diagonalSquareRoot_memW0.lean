-- Prove2me | solution 1 for Auto.diagonalSquareRoot_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:25.259905+00:00
-- url     : https://prove2.me/submissions/16ab45a3-9496-4210-9f95-d85957c6f03e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_0e.hex_89.Thm_Auto_aux_memW0_of_quadratic_decay
public import Theorems.hex_9c.hex_7f.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussian_half
public import Theorems.hex_56.hex_98.Thm_Auto_diagonalSquareRoot_bound
public import Theorems.hex_d1.hex_c1.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBump_two_le_quadratic
public import Theorems.hex_e9.hex_8a.Thm_Auto_aux_gaussian_integrable
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
public import Theorems.hex_9c.hex_13.Thm_Auto_gaussian_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    MemW0 (diagonalSquareRoot t₀ t₁) := by
  have ht₀ : 0 < t₀ := by linarith
  have ht₁ : 0 < t₁ := by linarith
  let σ : ℝ := t₀ * (Real.sqrt 2)⁻¹
  have hσ : 0 < σ := by
    dsimp [σ]
    positivity
  have hfreq_cont : Continuous (diagonalSquareRootFrequency t₀ t₁) := by
    unfold diagonalSquareRootFrequency
    apply Continuous.sqrt
    exact (gaussian_continuous.comp (continuous_const.mul continuous_id)).sub
      (gaussian_continuous.comp (continuous_const.mul continuous_id))
  have hfreq_bound (ξ : ℝ) :
      diagonalSquareRootFrequency t₀ t₁ ξ ≤ Auto.gaussian (σ * ξ) := by
    have hle : Auto.gaussian (t₀ * ξ) - Auto.gaussian (t₁ * ξ) ≤
        Auto.gaussian (t₀ * ξ) :=
      sub_le_self _ (aux_gaussian_pos _).le
    calc
      diagonalSquareRootFrequency t₀ t₁ ξ ≤ Real.sqrt (Auto.gaussian (t₀ * ξ)) :=
        Real.sqrt_le_sqrt hle
      _ = Auto.gaussian ((t₀ * (Real.sqrt 2)⁻¹) * ξ) := by
        rw [aux_diagonalSquareRoot_sqrtGaussian_half]
        congr 1
        ring
      _ = Auto.gaussian (σ * ξ) := by rfl
  have hfreq_int_real : Integrable (diagonalSquareRootFrequency t₀ t₁) := by
    have hgauss_int : Integrable (fun ξ : ℝ => Auto.gaussian (σ * ξ)) :=
      aux_gaussian_integrable.comp_mul_left' hσ.ne'
    refine hgauss_int.mono_nonneg hfreq_cont.aestronglyMeasurable
      (ae_of_all _ fun ξ => Real.sqrt_nonneg _) (ae_of_all _ hfreq_bound)
  have hfreq_int : Integrable (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ)) :=
    hfreq_int_real.ofReal
  have hinv_cont : Continuous (FourierTransformInv.fourierInv
      (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ))) := by
    change Continuous
      (VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ)
        (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ)))
    apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    · fun_prop
    · exact hfreq_int
  have hcont : Continuous (diagonalSquareRoot t₀ t₁) := by
    unfold diagonalSquareRoot
    exact Complex.continuous_re.comp hinv_cont
  let c : ℝ := C_diagonalSquareRoot 2 *
    ((t₀⁻¹ + t₀) + (t₁⁻¹ + t₁))
  have hC : 0 ≤ C_diagonalSquareRoot 2 := by
    rw [C_diagonalSquareRoot]
    apply mul_nonneg (Real.sqrt_nonneg _)
    have hfirst : 0 ≤ C_gaussianBumpDecay 0 2 := by
      unfold C_gaussianBumpDecay
      apply mul_nonneg <;> exact Real.rpow_nonneg (by positivity) _
    exact hfirst.trans (le_max_left _ _)
  have hc : 0 ≤ c := by
    dsimp [c]
    apply mul_nonneg hC
    have hsum₀ : 0 ≤ t₀⁻¹ + t₀ := by positivity
    have hsum₁ : 0 ≤ t₁⁻¹ + t₁ := by positivity
    linarith
  have hdecay (x : ℝ) : ‖(diagonalSquareRoot t₀ t₁ x : ℂ)‖ ≤
      c * (1 + x ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpoint := diagonalSquareRoot_bound 2 (by norm_num) ht hscale x
    have h₀ := aux_diagonalSquareRoot_scaledBracketBump_two_le_quadratic t₀ x ht₀
    have h₁ := aux_diagonalSquareRoot_scaledBracketBump_two_le_quadratic t₁ x ht₁
    calc
      |diagonalSquareRoot t₀ t₁ x| ≤ C_diagonalSquareRoot 2 *
          (scaledBracketBump 2 t₀ x + scaledBracketBump 2 t₁ x) := hpoint
      _ ≤ C_diagonalSquareRoot 2 *
          ((t₀⁻¹ + t₀) * (1 + x ^ 2)⁻¹ +
            (t₁⁻¹ + t₁) * (1 + x ^ 2)⁻¹) := by
        apply mul_le_mul_of_nonneg_left
        · exact add_le_add h₀ h₁
        · exact hC
      _ = c * (1 + x ^ 2)⁻¹ := by
        dsimp [c]
        ring
  have hcomplex : MemW0 (fun x : ℝ => (diagonalSquareRoot t₀ t₁ x : ℂ)) :=
    aux_memW0_of_quadratic_decay c hc (Complex.continuous_ofReal.comp hcont) hdecay
  refine ⟨hcont, ?_⟩
  have hEnvelope : wienerEnvelope (diagonalSquareRoot t₀ t₁) 1 =
      wienerEnvelope (fun x : ℝ => (diagonalSquareRoot t₀ t₁ x : ℂ)) 1 := by
    funext x
    simp [wienerEnvelope, Real.norm_eq_abs]
  rw [hEnvelope]
  exact hcomplex.2
end Auto
