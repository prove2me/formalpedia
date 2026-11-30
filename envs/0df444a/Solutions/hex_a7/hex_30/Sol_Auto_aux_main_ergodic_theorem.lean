-- Prove2me | solution 1 for Auto.aux_main_ergodic_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:27:53.762938+00:00
-- url     : https://prove2.me/submissions/d6d03671-1664-43ea-8330-be2f46e2111a

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_9a.hex_87.Thm_Auto_aux_ergodicJumpEnergy_eq_Lp_jumpEnergy
public import Theorems.hex_0b.hex_d6.Thm_Auto_aux_naturalVariationSeminorm_mono_two
public import Theorems.hex_f2.hex_5b.Thm_Auto_jump_estimates_imply_variation_enorm
public import Theorems.hex_3a.hex_7a.Thm_Auto_jump_estimates_imply_variation_endpoint_enorm
public import Theorems.hex_8a.hex_10.Thm_Auto_C_symmetric_ergodic_jump_estimate_pos
public import Theorems.hex_c3.hex_d4.Thm_Auto_symmetric_ergodic_jump_estimate
public import Theorems.hex_12.hex_a2.Thm_Auto_aux_jumpBoundRhsRewrite
public import Theorems.hex_f2.hex_a8.Thm_Auto_aux_jumpGrowth_two
public import Theorems.hex_f8.hex_3d.Thm_Auto_aux_jumpGrowth_as_variation_growth
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {n : ℕ} (hn : 2 ≤ n)
    (S : aux_ErgodicSystem X μ n) (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) {r : ℝ}
    (hr : (n = 2 ∧ 2 ≤ r) ∨
      (3 ≤ n ∧ (2 : ℝ) ^ ((n : ℝ) - 1) < r)) :
    aux_naturalVariationSeminorm (aux_ergodicAverageLp (by omega) S f hf) r ≤
      ENNReal.ofReal
        (C_main_ergodic_theorem n r *
          (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal)) := by
  rcases hr with htwo | hhigh
  · rcases htwo with ⟨hn2, hr⟩
    subst n
    let P : ℝ := ∏ i, (eLpNorm (f i) (2 * 2 : ℝ≥0∞) μ).toReal
    let C : ℝ := C_symmetric_ergodic_jump_estimate 2
    have hC : 0 ≤ C := (C_symmetric_ergodic_jump_estimate_pos (by omega)).le
    have hP : 0 ≤ P := by
      dsimp [P]
      exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hD : 0 ≤ C * P ^ 2 := mul_nonneg hC (sq_nonneg P)
    have hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (N : Fin (L + 1) → ℕ),
        StrictMono N → (∀ j, 0 < N j) →
        (∑ j : Fin L,
          ‖aux_ergodicAverageLp (by omega) S f hf (N j.succ) -
            aux_ergodicAverageLp (by omega) S f hf (N j.castSucc)‖ₑ ^ (2 : ℝ)) ≤
          ENNReal.ofReal (C * P ^ 2) *
            ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / (2 : ℝ))) := by
      intro L hL N hN hNpos
      calc
        (∑ j : Fin L,
          ‖aux_ergodicAverageLp (by omega) S f hf (N j.succ) -
            aux_ergodicAverageLp (by omega) S f hf (N j.castSucc)‖ₑ ^ (2 : ℝ)) =
            aux_ergodicJumpEnergy S N f := by
              simpa using
                (aux_ergodicJumpEnergy_eq_Lp_jumpEnergy (by omega) S N f hf).symm
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (jumpGrowth 2 L) *
            ∏ i, eLpNorm (f i) (2 * 2 : ℝ≥0∞) μ ^ 2 := by
          simpa [C] using symmetric_ergodic_jump_estimate (by omega)
            X μ S L (by omega) N hN hNpos f hf
        _ = ENNReal.ofReal (C * P ^ 2) * ENNReal.ofReal (jumpGrowth 2 L) := by
          simpa [C, P] using aux_jumpBoundRhsRewrite C (jumpGrowth 2 L) hC f hf
        _ = ENNReal.ofReal (C * P ^ 2) *
            ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / (2 : ℝ))) := by
          rw [aux_jumpGrowth_two]
    have hvar := jump_estimates_imply_variation_endpoint_enorm
      (aux_ergodicAverageLp (by omega) S f hf) hD hjump
    rw [show √(C * P ^ 2) = √C * P by
      rw [Real.sqrt_mul hC, Real.sqrt_sq hP]] at hvar
    have hsqrt : √C = (2 : ℝ) ^ 344 := by
      dsimp [C, C_symmetric_ergodic_jump_estimate]
      rw [show (688 : ℕ) = 344 * 2 by norm_num, pow_mul]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
    calc
      aux_naturalVariationSeminorm (aux_ergodicAverageLp (by omega) S f hf) r ≤
          aux_naturalVariationSeminorm (aux_ergodicAverageLp (by omega) S f hf) 2 :=
        aux_naturalVariationSeminorm_mono_two _ hr
      _ ≤ ENNReal.ofReal (√C * P) := hvar
      _ = ENNReal.ofReal
          (C_main_ergodic_theorem 2 r *
            (∏ i, (eLpNorm (f i) (2 * 2 : ℝ≥0∞) μ).toReal)) := by
          simp [C_main_ergodic_theorem, P, hsqrt]
  · rcases hhigh with ⟨hn3, hr⟩
    let r0 : ℝ := (2 : ℝ) ^ ((n : ℝ) - 1)
    let P : ℝ := ∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal
    let C : ℝ := C_symmetric_ergodic_jump_estimate n
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hr0 : 2 ≤ r0 := by
      dsimp [r0]
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (Real.rpow_one _).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hC : 0 ≤ C := (C_symmetric_ergodic_jump_estimate_pos hn).le
    have hP : 0 ≤ P := by
      dsimp [P]
      exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hD : 0 ≤ C * P ^ 2 := mul_nonneg hC (sq_nonneg P)
    have hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (N : Fin (L + 1) → ℕ),
        StrictMono N → (∀ j, 0 < N j) →
        (∑ j : Fin L,
          ‖aux_ergodicAverageLp (by omega) S f hf (N j.succ) -
            aux_ergodicAverageLp (by omega) S f hf (N j.castSucc)‖ₑ ^ (2 : ℝ)) ≤
          ENNReal.ofReal (C * P ^ 2) *
            ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / r0)) := by
      intro L hL N hN hNpos
      calc
        (∑ j : Fin L,
          ‖aux_ergodicAverageLp (by omega) S f hf (N j.succ) -
            aux_ergodicAverageLp (by omega) S f hf (N j.castSucc)‖ₑ ^ (2 : ℝ)) =
            aux_ergodicJumpEnergy S N f := by
              simpa using
                (aux_ergodicJumpEnergy_eq_Lp_jumpEnergy (by omega) S N f hf).symm
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (jumpGrowth n L) *
            ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 := by
          simpa [C] using symmetric_ergodic_jump_estimate hn
            X μ S L (by omega) N hN hNpos f hf
        _ = ENNReal.ofReal (C * P ^ 2) * ENNReal.ofReal (jumpGrowth n L) := by
          simpa [C, P] using aux_jumpBoundRhsRewrite C (jumpGrowth n L) hC f hf
        _ = ENNReal.ofReal (C * P ^ 2) *
            ENNReal.ofReal ((L : ℝ) ^ (1 - 2 / r0)) := by
          rw [aux_jumpGrowth_as_variation_growth]
    have hvar := jump_estimates_imply_variation_enorm
      (aux_ergodicAverageLp (by omega) S f hf) hr0 hD (by simpa [r0] using hr) hjump
    rw [show √(C * P ^ 2) = √C * P by
      rw [Real.sqrt_mul hC, Real.sqrt_sq hP]] at hvar
    have hn2 : n ≠ 2 := by omega
    have hsqrt : √C = (2 : ℝ) ^ (4 * n + 336) := by
      dsimp [C, C_symmetric_ergodic_jump_estimate]
      rw [show (8 * n + 672 : ℕ) = (4 * n + 336) * 2 by ring, pow_mul]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : (2 : ℝ) ^ (1 - 1 / r0) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 - 1 / r0) ≤ (2 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : 0 ≤ (1 / r0 : ℝ) := by positivity
          linarith
        _ = 2 := Real.rpow_one _
    have hratio : 0 ≤ (r / (r - r0)) ^ (1 / r) := by
      apply Real.rpow_nonneg
      apply div_nonneg
      · exact (show 0 < r by linarith).le
      · linarith
    have hRP : 0 ≤ (r / (r - r0)) ^ (1 / r) * P :=
      mul_nonneg hratio hP
    have hpow_nat : (2 : ℝ) ^ (4 * n + 337) =
        2 * (2 : ℝ) ^ (4 * n + 336) := by
      rw [show 4 * n + 337 = 1 + (4 * n + 336) by omega, pow_add]
      norm_num
    have hcoeff :
        (2 : ℝ) ^ (1 - 1 / r0) * (r / (r - r0)) ^ (1 / r) * (√C * P) ≤
          (2 : ℝ) ^ (4 * n + 337) * (r / (r - r0)) ^ (1 / r) * P := by
      rw [hsqrt, hpow_nat]
      have hA : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * n + 336) := by positivity
      generalize (2 : ℝ) ^ (4 * n + 336) = A at hA ⊢
      calc
        (2 : ℝ) ^ (1 - 1 / r0) * (r / (r - r0)) ^ (1 / r) * (A * P) =
            ((2 : ℝ) ^ (1 - 1 / r0) * A) *
              ((r / (r - r0)) ^ (1 / r) * P) := by ring
        _ ≤ (2 * A) * ((r / (r - r0)) ^ (1 / r) * P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hA) hRP
        _ = 2 * A * (r / (r - r0)) ^ (1 / r) * P := by ring
    rw [C_main_ergodic_theorem, if_neg hn2]
    apply le_trans hvar
    exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hcoeff)
end Auto
