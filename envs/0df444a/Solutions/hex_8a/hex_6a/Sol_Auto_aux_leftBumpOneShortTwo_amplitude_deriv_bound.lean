-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_amplitude_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:02.857485+00:00
-- url     : https://prove2.me/submissions/c3949be1-4a26-401f-9b9f-6c4be16c8e17

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_bc.hex_9b.Thm_Auto_aux_leftBumpOneShortTwo_product_deriv_bound_at
public import Theorems.hex_61.hex_7d.Thm_Auto_aux_leftBumpOneShortTwo_fourier_contDiff
public import Theorems.hex_b4.hex_7a.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_bound
public import Theorems.hex_38.hex_0d.Thm_Auto_aux_leftBumpOneShortTwo_amplitude_deriv_zero_outside
public import Theorems.hex_83.hex_8c.Thm_Auto_aux_leftBumpOneShortTwo_linear_iterated_bound
public import Theorems.hex_fe.hex_e1.Thm_Auto_aux_leftBumpOneShortTwo_cast_iterated_bound
public import Theorems.hex_97.hex_79.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_contDiff
public import Theorems.hex_f5.hex_c9.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_iterated_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ)
    (hk : k ≤ -1) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_leftBumpOneShortTwo_amplitude b k) xi‖ ≤
      64 * ((2 : ℝ) ^ 14 * C_uniPair) := by
  let B : ℝ := (2 : ℝ) ^ 14 * C_uniPair
  have hB : 0 ≤ B := by norm_num [B, C_uniPair]
  have hm' : m ≤ 2 := by omega
  by_cases hxi : xi ∈ aux_frequencyAnnulus
  · let L : ℝ → ℂ := fun y => 2 * Real.pi * Complex.I * (y : ℂ)
    let X : ℝ → ℂ := fun y => (y : ℂ)
    let H : ℝ → ℂ := aux_leftBumpOneShortTwo_fourier b
    have hL : ContDiff ℝ 2 L := by
      dsimp [L]
      exact contDiff_const.mul Complex.ofRealCLM.contDiff
    have hX : ContDiff ℝ 2 X := by
      dsimp [X]
      exact Complex.ofRealCLM.contDiff
    have hH : ContDiff ℝ 2 H := (aux_leftBumpOneShortTwo_fourier_contDiff b).of_le (by norm_num)
    have hHd : ContDiff ℝ 2 (deriv H) := by
      dsimp [H]
      exact aux_leftBumpOneShortTwo_fourier_deriv_contDiff b
    have hLbound : ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i L xi‖ ≤ 8 := by
      intro i hi
      simpa [L] using aux_leftBumpOneShortTwo_linear_iterated_bound xi hxi i hi
    have hXbound : ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i X xi‖ ≤ 1 := by
      intro i hi
      simpa [X] using aux_leftBumpOneShortTwo_cast_iterated_bound xi hxi i hi
    have hHbound : ∀ i : ℕ, i ≤ 2 → ‖iteratedDeriv i H xi‖ ≤ B := by
      intro i hi
      simpa [H, B] using aux_leftBumpOneShortTwo_fourier_deriv_bound b i (by omega) xi
    have hHdbound : ∀ i : ℕ, i ≤ 2 →
        ‖iteratedDeriv i (deriv H) xi‖ ≤ B := by
      intro i hi
      simpa [H, B] using aux_leftBumpOneShortTwo_fourier_deriv_iterated_bound b i hi xi
    have hLH := aux_leftBumpOneShortTwo_product_deriv_bound_at L H hL hH 8 B (by norm_num) hB xi
      hLbound hHbound m hm'
    have hXHd := aux_leftBumpOneShortTwo_product_deriv_bound_at X (deriv H) hX hHd 1 B
      (by norm_num) hB xi hXbound hHdbound m hm'
    have hpow : (2 : ℝ) ^ m ≤ 4 := by
      interval_cases m <;> norm_num
    have hLH' : ‖iteratedDeriv m (L * H) xi‖ ≤ 32 * B := by
      calc
        ‖iteratedDeriv m (L * H) xi‖ ≤ (2 : ℝ) ^ m * 8 * B := hLH
        _ ≤ 4 * 8 * B := by gcongr
        _ = 32 * B := by ring
    have hXHd' : ‖iteratedDeriv m (X * deriv H) xi‖ ≤ 4 * B := by
      calc
        ‖iteratedDeriv m (X * deriv H) xi‖ ≤ (2 : ℝ) ^ m * 1 * B := hXHd
        _ ≤ 4 * 1 * B := by gcongr
        _ = 4 * B := by ring
    have hcknonneg : 0 ≤ (2 : ℝ) ^ k :=
      (zpow_pos (by norm_num) _).le
    have hckle : (2 : ℝ) ^ k ≤ 1 := by
      calc
        (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 := by norm_num
    have hcnorm : ‖((2 : ℂ) ^ k)‖ ≤ 1 := by
      rw [norm_zpow]
      norm_num
      omega
    have hPAt : ContDiffAt ℝ (m : ℕ∞) (L * H) xi := by
      apply ((hL.mul hH).of_le (m := (m : WithTop ℕ∞)) ?_).contDiffAt
      apply WithTop.coe_le_coe.mpr
      exact_mod_cast hm'
    let Q : ℝ → ℂ := fun x => ((2 : ℂ) ^ k) * (X * deriv H) x
    have hQ : ContDiff ℝ 2 Q := by
      dsimp [Q]
      exact contDiff_const.mul (hX.mul hHd)
    have hQAt : ContDiffAt ℝ (m : ℕ∞) Q xi := by
      apply (hQ.of_le
        (m := (m : WithTop ℕ∞)) ?_).contDiffAt
      apply WithTop.coe_le_coe.mpr
      exact_mod_cast hm'
    have hformula : aux_leftBumpOneShortTwo_amplitude b k = fun x => (L * H) x - Q x := by
      funext x
      dsimp [aux_leftBumpOneShortTwo_amplitude, L, X, H, Q]
      rw [iteratedDeriv_one]
      ring
    rw [hformula]
    change ‖iteratedDeriv m ((L * H) - Q) xi‖ ≤ 64 * B
    rw [iteratedDeriv_sub hPAt hQAt]
    have hQderiv : iteratedDeriv m Q xi =
        ((2 : ℂ) ^ k) * iteratedDeriv m (X * deriv H) xi := by
      dsimp [Q]
      rw [iteratedDeriv_const_mul_field]
      rfl
    rw [hQderiv]
    calc
      ‖iteratedDeriv m (L * H) xi -
          ((2 : ℂ) ^ k) * iteratedDeriv m (X * deriv H) xi‖ ≤
          ‖iteratedDeriv m (L * H) xi‖ +
            ‖((2 : ℂ) ^ k) * iteratedDeriv m (X * deriv H) xi‖ :=
        norm_sub_le _ _
      _ = ‖iteratedDeriv m (L * H) xi‖ +
          ‖((2 : ℂ) ^ k)‖ * ‖iteratedDeriv m (X * deriv H) xi‖ := by
        rw [norm_mul]
      _ ≤ 32 * B + 1 * (4 * B) := by gcongr
      _ ≤ 64 * B := by nlinarith
  · rw [aux_leftBumpOneShortTwo_amplitude_deriv_zero_outside b k m xi hxi, norm_zero]
    positivity
end Auto
