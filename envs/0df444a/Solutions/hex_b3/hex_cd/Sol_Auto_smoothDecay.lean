-- Prove2me | solution 1 for Auto.smoothDecay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:11:54.085073+00:00
-- url     : https://prove2.me/submissions/b0759e46-ec0d-4010-beeb-2442bb7c7e64

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a4.hex_ab.Thm_Auto_aux_integrable_iteratedDeriv_of_contDiff_compactSupport
public import Theorems.hex_95.hex_95.Thm_Auto_aux_norm_inverseFourier_le_integral_norm
public import Theorems.hex_b3.hex_e3.Thm_Auto_aux_norm_le_two_mul_add_mul_inv_one_add_sq
public import Theorems.hex_0e.hex_89.Thm_Auto_aux_memW0_of_quadratic_decay
public import Theorems.hex_6a.hex_0d.Thm_Auto_aux_inverseFourier_iteratedDeriv_decay

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 2 ≤ N) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta) (hzetaSupport : HasCompactSupport zeta) :
    MemW0 (FourierTransformInv.fourierInv zeta) ∧
      ∀ x : ℝ, x ≠ 0 →
        ‖FourierTransformInv.fourierInv zeta x‖ ≤
          min (∫ xi : ℝ, ‖zeta xi‖)
            ((2 * Real.pi)⁻¹ ^ N * |x|⁻¹ ^ N *
              ∫ xi : ℝ, ‖iteratedDeriv N zeta xi‖) := by
  have hzetaInt : ∀ n : ℕ, n ≤ N → Integrable (iteratedDeriv n zeta) :=
    fun n hn => aux_integrable_iteratedDeriv_of_contDiff_compactSupport N n zeta hzeta
      hzetaSupport hn
  have hcont : Continuous (FourierTransformInv.fourierInv zeta) := by
    change Continuous (VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) zeta)
    apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    · fun_prop
    · exact hzetaInt 0 zero_le
  have hzetaTwo : ContDiff ℝ 2 zeta :=
    hzeta.of_le (by exact_mod_cast hN)
  have hzetaIntTwo : ∀ n : ℕ, n ≤ 2 → Integrable (iteratedDeriv n zeta) :=
    fun n hn => hzetaInt n (hn.trans hN)
  let a : ℝ := ∫ xi : ℝ, ‖zeta xi‖
  let b : ℝ := (2 * Real.pi)⁻¹ ^ 2 * ∫ xi : ℝ, ‖iteratedDeriv 2 zeta xi‖
  have ha : 0 ≤ a := by
    dsimp [a]
    exact integral_nonneg fun _ => norm_nonneg _
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hquad (x : ℝ) :
      ‖FourierTransformInv.fourierInv zeta x‖ ≤
        2 * (a + b) * (1 + x ^ 2)⁻¹ := by
    apply aux_norm_le_two_mul_add_mul_inv_one_add_sq a b ha hb
    · intro y
      simpa only [a] using aux_norm_inverseFourier_le_integral_norm zeta y
    · intro y hy
      calc
        ‖FourierTransformInv.fourierInv zeta y‖ ≤
            (2 * Real.pi)⁻¹ ^ 2 * |y|⁻¹ ^ 2 *
              ∫ xi : ℝ, ‖iteratedDeriv 2 zeta xi‖ :=
          aux_inverseFourier_iteratedDeriv_decay 2 zeta hzetaTwo hzetaIntTwo y hy
        _ = b * |y|⁻¹ ^ 2 := by
          dsimp only [b]
          ring
  have hmem : MemW0 (FourierTransformInv.fourierInv zeta) :=
    aux_memW0_of_quadratic_decay (2 * (a + b)) (by positivity) hcont hquad
  refine ⟨hmem, ?_⟩
  intro x hx
  refine le_min (aux_norm_inverseFourier_le_integral_norm zeta x) ?_
  exact aux_inverseFourier_iteratedDeriv_decay N zeta hzeta hzetaInt x hx
end Auto
