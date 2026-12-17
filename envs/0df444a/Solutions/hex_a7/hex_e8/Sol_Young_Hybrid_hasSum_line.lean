-- Prove2me | solution 1 for Young.Hybrid.hasSum_line
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:58:44.716273+00:00
-- url     : https://prove2.me/submissions/2b1e046f-3fee-4eee-a904-1a2bcc6b6050

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_65.hex_c4.Thm_Young_Hybrid_continuous_wDer
import Theorems.hex_cf.hex_04.Thm_Young_Hybrid_differentiable_mellinW
import Theorems.hex_23.hex_78.Thm_Young_Hybrid_integrable_of_decay
import Theorems.hex_36.hex_50.Thm_Young_Hybrid_norm_lineTerm
import Theorems.hex_47.hex_4a.Thm_Young_Hybrid_norm_mellinW_le
import Theorems.hex_f9.hex_48.Thm_Young_Hybrid_w_eq_zero_of_notMem
import Mathlib

/-!
# The Mellin step of Proposition 5.3 (blueprint, stage 7)

For the smooth weight `w` (supported in `(1/4, 2)`), a Dirichlet series `Z(s) = Σ aₙ n^{-s}` with a
simple pole at `s = 1` (`Z = E/(s-1) + F` with `E`, `F` holomorphic on `Re s > 0`) and polynomial
growth on vertical lines, `mellin_shift` gives, for `X > 0` and `0 < ε < 1`,
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + it) X^{ε+it} Z(ε + it) dt`.

The ingredients are the decay `w̃(σ + it) ≪ (1 + |t|)^{-3}` (three integrations by parts,
`norm_mellinW_le`), Mellin inversion on `Re s = 2`, the interchange of sum and integral, and the
contour shift of stage 6. `mellin_shift_zCont` specialises it to `Z_{c,d}` of Lemma 5.1.
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid

















theorem continuousOn_ofReal_cpow (c : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ c) (Icc (1 / 8) 4) := fun u hu ↦ by
  have hu0 : (0 : ℝ) < u := by linarith [hu.1]
  exact (continuous_ofReal.continuousAt.cpow continuousAt_const
    (ofReal_mem_slitPlane.2 hu0)).continuousWithinAt

theorem continuousOn_mellinI_integrand (w : YWeight) (j : ℕ) (c : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ c * wDer w j u) (Icc (1 / 8) 4) :=
  (continuousOn_ofReal_cpow c).mul (continuous_wDer w j).continuousOn















theorem mellinConvergent_w (w : YWeight) (s : ℂ) :
    MellinConvergent (fun u ↦ (w.w u : ℂ)) s := by
  have h1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (w.w t : ℂ)) (Icc (1 / 8) 4) := by
    refine ContinuousOn.integrableOn_Icc ?_
    simpa [wDer, smul_eq_mul] using continuousOn_mellinI_integrand w 0 (s - 1)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun x hx ↦ ?_
  have : x ∉ Ioo (1 / 4 : ℝ) 2 := fun h ↦ hx.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [w_eq_zero_of_notMem w this]



theorem verticalIntegrable_mellinW (w : YWeight) {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) :
    VerticalIntegrable (mellinW w) σ := by
  obtain ⟨K, hK⟩ := norm_mellinW_le w hσ
  refine integrable_of_decay (K := K) (p := 3)
    ((differentiable_mellinW w).continuous.comp (by fun_prop)) (by norm_num) fun y ↦ ?_
  have := hK (σ + y * I) (by simp) (by simpa using hσ2)
  simpa using this

/-- Mellin inversion for the weight on the line `Re s = σ`. -/
theorem w_eq_mellinInv (w : YWeight) {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) {x : ℝ} (hx : 0 < x) :
    (w.w x : ℂ) = 1 / (2 * Real.pi) * ∫ y : ℝ, (x : ℂ) ^ (-(σ + y * I)) * mellinW w (σ + y * I) := by
  have := mellinInv_mellin_eq σ (fun u ↦ (w.w u : ℂ)) hx (mellinConvergent_w w σ)
    (verticalIntegrable_mellinW w hσ hσ2)
    (continuous_ofReal.comp w.smooth.continuous).continuousAt
  rw [← this, mellinInv]
  simp [mellinW, smul_eq_mul]

theorem div_cpow_neg {n X : ℝ} (hn : 0 ≤ n) (hX : 0 < X) (s : ℂ) :
    (((n / X : ℝ)) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (X : ℂ) ^ s := by
  rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg hn (inv_nonneg.2 hX.le),
    ofReal_inv, inv_cpow_ofReal_nonneg hX.le]
  congr 1
  rw [cpow_neg, inv_inv]





theorem integral_lineTerm (w : YWeight) {X : ℝ} (hX : 0 < X) (a : ℕ → ℂ) (n : ℕ) :
    ∫ y, lineTerm w X a n y = a n * w.w (n / X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ y : ℝ, -((2 : ℝ) + y * I : ℂ) ≠ 0 := fun y h ↦ by
      have := congrArg Complex.re h; simp at this
    simp only [lineTerm, Nat.cast_zero, zero_cpow (h0 _), mul_zero, zero_mul, integral_zero,
      zero_div, w_eq_zero_of_notMem w (by norm_num : (0 : ℝ) ∉ Ioo (1 / 4) 2), ofReal_zero]
  · have hx : 0 < (n : ℝ) / X := div_pos (by exact_mod_cast hn) hX
    rw [w_eq_mellinInv w (by norm_num : (0 : ℝ) < 2) le_rfl hx, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [lineTerm]
    rw [div_cpow_neg (Nat.cast_nonneg n) hX]
    push_cast
    ring

theorem integrable_lineTerm (w : YWeight) {X : ℝ} (hX : 0 < X) (a : ℕ → ℂ) (n : ℕ) :
    Integrable (lineTerm w X a n) := by
  have hM := verticalIntegrable_mellinW w (by norm_num : (0 : ℝ) < 2) le_rfl
  have hcont : Continuous (lineTerm w X a n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ y : ℝ, -((2 : ℝ) + y * I : ℂ) ≠ 0 := fun y h ↦ by
        have := congrArg Complex.re h; simp at this
      have : lineTerm w X a 0 = fun _ ↦ 0 := funext fun y ↦ by
        simp only [lineTerm, Nat.cast_zero, zero_cpow (h0 y), mul_zero, zero_mul]
      rw [this]; exact continuous_const
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
      unfold lineTerm
      refine (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn'))).mul
        (continuous_const.mul ((Continuous.const_cpow (by fun_prop) (Or.inl hX')).mul
          ((differentiable_mellinW w).continuous.comp (by fun_prop))))
  obtain ⟨K, hK⟩ := norm_mellinW_le w (by norm_num : (0 : ℝ) < 2)
  refine integrable_of_decay (K := ‖a n‖ * (n : ℝ) ^ (-2 : ℝ) * X ^ (2 : ℝ) / (2 * Real.pi) * K)
    (p := 3) hcont (by norm_num) fun y ↦ ?_
  rw [norm_lineTerm w hX, mul_assoc]
  have := hK ((2 : ℝ) + y * I) (by simp) (by simp)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)











end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

/-- Mellin inversion and interchange: `Σ aₙ w(n/X) = (1/2π) ∫ w̃(2+iy) X^{2+iy} Z(2+iy) dy`. -/
theorem solution (w : YWeight) {X : ℝ} (hX : 0 < X) {a : ℕ → ℂ} {Z : ℂ → ℂ}
    (hsum : ∀ y : ℝ, HasSum (fun n ↦ a n * (n : ℂ) ^ (-((2 : ℝ) + y * I))) (Z ((2 : ℝ) + y * I)))
    (hnorm : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-2 : ℝ)) :
    HasSum (fun n ↦ a n * w.w (n / X))
      (1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w ((2 : ℝ) + y * I) * (X : ℂ) ^ ((2 : ℝ) + y * I) *
        Z ((2 : ℝ) + y * I)) := by
  have hM := verticalIntegrable_mellinW w (by norm_num : (0 : ℝ) < 2) le_rfl
  have h := hasSum_integral_of_summable_integral_norm (F := lineTerm w X a)
    (integrable_lineTerm w hX a) (by
      have hs : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-2 : ℝ) * X ^ (2 : ℝ) / (2 * Real.pi) *
          ∫ y : ℝ, ‖mellinW w ((2 : ℝ) + y * I)‖ :=
        ((hnorm.mul_right (X ^ (2 : ℝ))).div_const (2 * Real.pi)).mul_right _
      refine hs.congr fun n ↦ ?_
      rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ (norm_lineTerm w hX a n y).symm))
  simp_rw [integral_lineTerm w hX] at h
  convert h using 1
  all_goals try (with_reducible_and_instances rfl)
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [lineTerm]
  rw [((hsum y).mul_right _).tsum_eq]
  ring
