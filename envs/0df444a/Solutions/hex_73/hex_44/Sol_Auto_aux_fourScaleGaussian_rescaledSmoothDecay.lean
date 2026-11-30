-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_rescaledSmoothDecay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:38:13.186418+00:00
-- url     : https://prove2.me/submissions/c69305ec-5e19-4a79-992e-35523319e8c8

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_95.hex_95.Thm_Auto_aux_norm_inverseFourier_le_integral_norm
public import Theorems.hex_b3.hex_cd.Thm_Auto_smoothDecay
public import Theorems.hex_c7.hex_6d.Thm_Auto_min_and_bracket
public import Theorems.hex_92.hex_a6.Thm_Auto_aux_inverseFourier_comp_mul_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 2 ≤ N) (r : ℝ → ℂ)
    (hr : ContDiff ℝ N r) (hrcompact : HasCompactSupport r)
    (A B a : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : (∫ xi : ℝ, ‖r xi‖) ≤ A)
    (hNth : ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      (∫ xi : ℝ, ‖iteratedDeriv N r xi‖) ≤ B)
    (ha : 0 < a) :
    MemW0 (FourierTransformInv.fourierInv (fun xi : ℝ => r (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv (fun xi : ℝ => r (a * xi)) x‖ ≤
        (2 : ℝ) ^ N * max A B * scaledBracketBump N a x := by
  have _hB := hB
  let R : ℝ → ℂ := fun xi => r (a * xi)
  have hRcont : ContDiff ℝ N R := by
    dsimp [R]
    exact hr.comp (by fun_prop)
  have hRcompact : HasCompactSupport R := by
    simpa only [R, smul_eq_mul] using hrcompact.comp_smul (ne_of_gt ha)
  have hRmem : MemW0 (FourierTransformInv.fourierInv R) :=
    (smoothDecay N hN R hRcont hRcompact).1
  refine ⟨hRmem, ?_⟩
  have hM : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hpowTwo : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  intro x
  have hbase : ‖FourierTransformInv.fourierInv r (a⁻¹ * x)‖ ≤
      (2 : ℝ) ^ N * max A B * bracketBump (a⁻¹ * x) ^ N := by
    by_cases hx : a⁻¹ * x = 0
    · rw [hx]
      calc
        ‖FourierTransformInv.fourierInv r 0‖ ≤ ∫ xi : ℝ, ‖r xi‖ :=
          aux_norm_inverseFourier_le_integral_norm r 0
        _ ≤ A := hzero
        _ ≤ max A B := le_max_left _ _
        _ = 1 * max A B * bracketBump 0 ^ N := by simp [bracketBump]
        _ ≤ (2 : ℝ) ^ N * max A B * bracketBump 0 ^ N := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpowTwo hM) (by simp [bracketBump])
    · have hdecay := (smoothDecay N hN r hr hrcompact).2 (a⁻¹ * x) hx
      have hderiv :
          ((2 * Real.pi)⁻¹ : ℝ) ^ N * |a⁻¹ * x|⁻¹ ^ N *
              (∫ xi : ℝ, ‖iteratedDeriv N r xi‖) ≤
            |a⁻¹ * x|⁻¹ ^ N * B := by
        calc
          ((2 * Real.pi)⁻¹ : ℝ) ^ N * |a⁻¹ * x|⁻¹ ^ N *
              (∫ xi : ℝ, ‖iteratedDeriv N r xi‖) =
            |a⁻¹ * x|⁻¹ ^ N *
              (((2 * Real.pi)⁻¹ : ℝ) ^ N *
                (∫ xi : ℝ, ‖iteratedDeriv N r xi‖)) := by ring
          _ ≤ |a⁻¹ * x|⁻¹ ^ N * B :=
            mul_le_mul_of_nonneg_left hNth (by positivity)
      have hmin :
          min (∫ xi : ℝ, ‖r xi‖)
              (((2 * Real.pi)⁻¹ : ℝ) ^ N * |a⁻¹ * x|⁻¹ ^ N *
                ∫ xi : ℝ, ‖iteratedDeriv N r xi‖) ≤
            max A B * min 1 (|a⁻¹ * x|⁻¹ ^ N) := by
        calc
          min (∫ xi : ℝ, ‖r xi‖)
              (((2 * Real.pi)⁻¹ : ℝ) ^ N * |a⁻¹ * x|⁻¹ ^ N *
                ∫ xi : ℝ, ‖iteratedDeriv N r xi‖) ≤
              min A (|a⁻¹ * x|⁻¹ ^ N * B) := min_le_min hzero hderiv
          _ = min A (B * |a⁻¹ * x|⁻¹ ^ N) := by ring_nf
          _ ≤ min (max A B) (max A B * |a⁻¹ * x|⁻¹ ^ N) :=
            min_le_min (le_max_left _ _) (mul_le_mul_of_nonneg_right
              (le_max_right _ _) (by positivity))
          _ = max A B * min 1 (|a⁻¹ * x|⁻¹ ^ N) := by
            simpa only [mul_one] using
              (mul_min_of_nonneg 1 (|a⁻¹ * x|⁻¹ ^ N) hM).symm
      have hbracket : min 1 (|a⁻¹ * x|⁻¹ ^ N) ≤
          (2 : ℝ) ^ N * bracketBump (a⁻¹ * x) ^ N :=
        min_and_bracket N (by omega) (a⁻¹ * x)
      calc
        ‖FourierTransformInv.fourierInv r (a⁻¹ * x)‖ ≤
            min (∫ xi : ℝ, ‖r xi‖)
              (((2 * Real.pi)⁻¹ : ℝ) ^ N * |a⁻¹ * x|⁻¹ ^ N *
                ∫ xi : ℝ, ‖iteratedDeriv N r xi‖) := hdecay
        _ ≤ max A B * min 1 (|a⁻¹ * x|⁻¹ ^ N) := hmin
        _ ≤ max A B * ((2 : ℝ) ^ N * bracketBump (a⁻¹ * x) ^ N) :=
          mul_le_mul_of_nonneg_left hbracket hM
        _ = (2 : ℝ) ^ N * max A B * bracketBump (a⁻¹ * x) ^ N := by ring
  rw [show FourierTransformInv.fourierInv R x =
      FourierTransformInv.fourierInv (fun xi : ℝ => r (a * xi)) x by rfl,
    aux_inverseFourier_comp_mul_pos r a x ha, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ha.le)]
  calc
    a⁻¹ * ‖FourierTransformInv.fourierInv r (a⁻¹ * x)‖ ≤
        a⁻¹ * ((2 : ℝ) ^ N * max A B * bracketBump (a⁻¹ * x) ^ N) :=
      mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr ha.le)
    _ = (2 : ℝ) ^ N * max A B * scaledBracketBump N a x := by
      simp only [scaledBracketBump, bracketBump]
      ring
end Auto
