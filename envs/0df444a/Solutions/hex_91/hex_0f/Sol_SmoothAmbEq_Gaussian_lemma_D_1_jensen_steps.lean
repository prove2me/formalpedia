-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.lemma_D_1_jensen_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:02:56.69544+00:00
-- url     : https://prove2.me/submissions/31127cf6-9e35-4ac4-bcc1-65f589e2c5a5

import Mathlib

open MeasureTheory Set

namespace HolderD

theorem three_term (p : ℝ) (hp : 1 ≤ p) (a b c : ℝ) :
    |(a + b + c) / 3| ^ p ≤ (|a| ^ p + |b| ^ p + |c| ^ p) / 3 := by
  have hp0 : 0 ≤ p := by linarith
  have h1 : |(a + b + c) / 3| ≤ (|a| + |b| + |c|) / 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have := abs_add_three a b c
    linarith
  have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hp0
  have hJ := (convexOn_rpow hp).map_sum_le (t := Finset.univ) (w := fun _ : Fin 3 => (1 / 3 : ℝ))
    (p := ![|a|, |b|, |c|]) (by intros; norm_num) (by simp)
    (by intro i _; fin_cases i <;> simp [abs_nonneg])
  simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hJ
  calc |(a + b + c) / 3| ^ p ≤ ((|a| + |b| + |c|) / 3) ^ p := h2
    _ = (1 / 3 * |a| + 1 / 3 * |b| + 1 / 3 * |c|) ^ p := by ring_nf
    _ ≤ 1 / 3 * |a| ^ p + 1 / 3 * |b| ^ p + 1 / 3 * |c| ^ p := hJ
    _ = (|a| ^ p + |b| ^ p + |c| ^ p) / 3 := by ring

theorem holder_interval (p : ℝ) (hp : 1 ≤ p) {t s : ℝ} (hts : t ≤ s) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume t s)
    (hfp : IntervalIntegrable (fun u => |f u| ^ p) volume t s) :
    |∫ u in t..s, f u| ^ p ≤ (s - t) ^ (p - 1) * ∫ u in t..s, |f u| ^ p := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hts with h | h
  · subst h; simp [Real.zero_rpow hp0.ne']
  set L := s - t with hL
  have hL0 : 0 < L := sub_pos.2 h
  rw [intervalIntegral.integral_of_le hts, intervalIntegral.integral_of_le hts]
  set A := ∫ u in Ioc t s, |f u| with hA
  have h1 : |∫ u in Ioc t s, f u| ≤ A := by
    have := norm_integral_le_integral_norm (μ := volume.restrict (Ioc t s)) f
    simpa [Real.norm_eq_abs] using this
  have hvol : volume (Ioc t s) = ENNReal.ofReal L := Real.volume_Ioc
  have hJ := (convexOn_rpow hp).map_set_average_le (μ := volume) (t := Ioc t s)
    (f := fun u => |f u|) ((Real.continuous_rpow_const hp0.le).continuousOn) isClosed_Ici
    (by rw [hvol]; simpa using hL0) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    (Filter.Eventually.of_forall (fun u => abs_nonneg (f u))) hf.1.norm hfp.1
  have hvr : volume.real (Ioc t s) = L := by
    simp only [Measure.real, hvol, ENNReal.toReal_ofReal hL0.le]
  simp only [setAverage_eq, smul_eq_mul, hvr] at hJ
  have hA0 : 0 ≤ A := integral_nonneg (fun u => abs_nonneg _)
  calc |∫ u in Ioc t s, f u| ^ p ≤ A ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
    _ = L ^ p * (L⁻¹ * A) ^ p := by
        rw [← Real.mul_rpow hL0.le (by positivity)]; congr 1; field_simp
    _ ≤ L ^ p * (L⁻¹ * ∫ u in Ioc t s, |f u| ^ p) := by
        apply mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = L ^ (p - 1) * ∫ u in Ioc t s, |f u| ^ p := by
        rw [Real.rpow_sub_one hL0.ne']; field_simp

end HolderD

theorem solution (p : ℝ) (hp : 1 ≤ p) :
    (∀ a b c : ℝ, |(a + b + c) / 3| ^ p ≤ (|a| ^ p + |b| ^ p + |c| ^ p) / 3) ∧
    ∀ {t s : ℝ}, t ≤ s → ∀ f : ℝ → ℝ, IntervalIntegrable f volume t s →
      IntervalIntegrable (fun u => |f u| ^ p) volume t s →
      |∫ u in t..s, f u| ^ p ≤ (s - t) ^ (p - 1) * ∫ u in t..s, |f u| ^ p :=
  ⟨HolderD.three_term p hp, fun hts f hf hfp => HolderD.holder_interval p hp hts f hf hfp⟩
