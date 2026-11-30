-- Prove2me | solution 1 for CasiniHuerta.Geometry.long_distance_limit
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:23.630953+00:00
-- url     : https://prove2.me/submissions/2f609866-b475-445c-b596-4fac69ce1670

import Mathlib
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane

section  -- helper module CHLong
namespace CHLong
open Filter Topology MeasureTheory

variable {n : ℕ}

theorem translate (B : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in (· + v) '' B, g y = ∫ y in B, g (y + v) :=
  (measurePreserving_add_right volume v).setIntegral_image_emb (measurableEmbedding_addRight v) g B

theorem pt_lim (k : ℕ) (c : ℝ) (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun L : ℝ => c * (L ^ k / dist x (y + L • e) ^ k)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun L : ℝ => L⁻¹ • (x - y) - e) atTop (𝓝 ((0:ℝ) • (x - y) - e)) :=
    (tendsto_inv_atTop_zero.smul_const (x - y)).sub_const e
  have h2 : Tendsto (fun L : ℝ => ‖L⁻¹ • (x - y) - e‖) atTop (𝓝 1) := by
    have := h1.norm; simpa [he] using this
  have h3 : Tendsto (fun L : ℝ => c * (‖L⁻¹ • (x - y) - e‖⁻¹) ^ k) atTop (𝓝 (c * (1⁻¹) ^ k)) :=
    ((h2.inv₀ one_ne_zero).pow k).const_mul c
  simp only [inv_one, one_pow, mul_one] at h3
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  congr 1
  rw [dist_eq_norm, ← div_pow]
  congr 1
  have : x - (y + L • e) = L • (L⁻¹ • (x - y) - e) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; abel
  rw [this, norm_smul, Real.norm_of_nonneg hL.le]
  field_simp

theorem gmeas (k : ℕ) (c L : ℝ) (e : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      c * (L ^ k / dist p.1 (p.2 + L • e) ^ k)) := by
  fun_prop

theorem bound (k : ℕ) (c L M : ℝ) (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (hM : 0 ≤ M) (hL : 4 * M + 1 ≤ L) (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖c * (L ^ k / dist x (y + L • e) ^ k)‖ ≤ |c| * 2 ^ k := by
  have hL0 : 0 < L := by linarith
  have hd : L / 2 ≤ dist x (y + L • e) := by
    rw [dist_eq_norm]
    have : x - (y + L • e) = (x - y) - L • e := by abel
    rw [this]
    have h1 : ‖L • e‖ = L := by rw [norm_smul, he, Real.norm_of_nonneg hL0.le, mul_one]
    have h2 := norm_sub_norm_le (L • e) (x - y)
    have h3 := norm_sub_le x y
    have h4 : ‖L • e - (x - y)‖ = ‖x - y - L • e‖ := norm_sub_rev _ _
    linarith
  have hd0 : 0 < dist x (y + L • e) := by linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  rw [abs_of_nonneg (by positivity), ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hd0]; linarith

theorem core (k : ℕ) (c : ℝ) (A B : Set (EuclideanSpace ℝ (Fin n))) (hA : Bornology.IsBounded A)
    (hAm : MeasurableSet A) (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    Tendsto (fun L : ℝ => ∫ x in A, ∫ y in B, c * (L ^ k / dist x (y + L • e) ^ k))
      atTop (𝓝 (c * (volume A).toReal * (volume B).toReal)) := by
  obtain ⟨rA, hrA⟩ := hA.subset_closedBall 0
  obtain ⟨rB, hrB⟩ := hB.subset_closedBall 0
  set M := max (max rA rB) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hxM : ∀ x ∈ A, ‖x‖ ≤ M := by
    intro x hx; have := hrA hx; simp only [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  have hyM : ∀ y ∈ B, ‖y‖ ≤ M := by
    intro y hy; have := hrB hy; simp only [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hlimit : c * (volume A).toReal * (volume B).toReal = ∫ x in A, c * (volume B).toReal := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]; ring
  rw [hlimit]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => |c| * 2 ^ k * (volume B).toReal)
  · apply Eventually.of_forall; intro L
    exact ((gmeas k c L e).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (4 * M + 1)] with L hL
    rw [ae_restrict_iff' hAm]
    apply Eventually.of_forall; intro x hx
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B) hB.measure_lt_top
      (C := |c| * 2 ^ k) (f := fun y => c * (L ^ k / dist x (y + L • e) ^ k))
      (fun y hy => bound k c L M e he hM hL x y (hxM x hx) (hyM y hy))
    rw [measureReal_def] at this
    linarith
  · exact integrable_const _
  · rw [ae_restrict_iff' hAm]
    apply Eventually.of_forall; intro x hx
    have hc : ∫ y in B, c = c * (volume B).toReal := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]; ring
    rw [← hc]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => |c| * 2 ^ k)
    · apply Eventually.of_forall; intro L
      exact ((gmeas k c L e).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (4 * M + 1)] with L hL
      rw [ae_restrict_iff' hBm]
      exact Eventually.of_forall (fun y hy => bound k c L M e he hM hL x y (hxM x hx) (hyM y hy))
    · exact integrable_const _
    · exact Eventually.of_forall (fun y => pt_lim k c e he x y)

theorem main_gen (D : ℕ) (c : ℝ)
    (A B : Set (EuclideanSpace ℝ (Fin (D - 1)))) (hA : Bornology.IsBounded A)
    (hAm : MeasurableSet A) (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (e : EuclideanSpace ℝ (Fin (D - 1))) (he : ‖e‖ = 1) :
    Tendsto (fun L : ℝ => L ^ (2 * (D - 1)) *
        CasiniHuerta.Geometry.hyperplaneMI D (fun _ => c) A ((· + L • e) '' B))
      atTop (𝓝 (c * (volume A).toReal * (volume B).toReal)) := by
  apply (core (2 * (D - 1)) c A B hA hAm hB hBm e he).congr
  intro L
  unfold CasiniHuerta.Geometry.hyperplaneMI
  rw [← integral_const_mul]
  congr 1; funext x
  rw [translate, ← integral_const_mul]
  congr 1; funext y
  ring

theorem img (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : Bornology.IsBounded A) (hAm : MeasurableSet A) :
    Bornology.IsBounded (R '' A) ∧ MeasurableSet (R '' A) ∧ volume (R '' A) = volume A := by
  have hpre : R '' A = R.symm ⁻¹' A := R.toEquiv.image_eq_preimage_symm A
  refine ⟨R.lipschitz.isBounded_image hA, ?_, ?_⟩
  · rw [hpre]; exact hAm.preimage R.symm.continuous.measurable
  · rw [hpre]; exact R.symm.measurePreserving.measure_preimage hAm.nullMeasurableSet

end CHLong
end

open Filter Topology MeasureTheory
open CasiniHuerta.Geometry

theorem solution (D : ℕ) (hD : 2 ≤ D) (c : ℝ)
    (A B : Set (EuclideanSpace ℝ (Fin (D - 1)))) (hA : Bornology.IsBounded A)
    (hAm : MeasurableSet A) (hB : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (e : EuclideanSpace ℝ (Fin (D - 1))) (he : ‖e‖ = 1) :
    Tendsto (fun L : ℝ => L ^ (2 * (D - 1)) * hyperplaneMI D (fun _ => c) A ((· + L • e) '' B))
      atTop (𝓝 (c * (volume A).toReal * (volume B).toReal)) ∧
    ∀ (R₁ R₂ : EuclideanSpace ℝ (Fin (D - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (D - 1)))
      (e' : EuclideanSpace ℝ (Fin (D - 1))), ‖e'‖ = 1 →
      Tendsto (fun L : ℝ =>
          L ^ (2 * (D - 1)) * hyperplaneMI D (fun _ => c) (R₁ '' A) ((· + L • e') '' (R₂ '' B)))
        atTop (𝓝 (c * (volume A).toReal * (volume B).toReal)) := by
  refine ⟨CHLong.main_gen D c A B hA hAm hB hBm e he, ?_⟩
  intro R₁ R₂ e' he'
  obtain ⟨h1, h2, h3⟩ := CHLong.img R₁ A hA hAm
  obtain ⟨g1, g2, g3⟩ := CHLong.img R₂ B hB hBm
  have := CHLong.main_gen D c (R₁ '' A) (R₂ '' B) h1 h2 g1 g2 e' he'
  rwa [h3, g3] at this
