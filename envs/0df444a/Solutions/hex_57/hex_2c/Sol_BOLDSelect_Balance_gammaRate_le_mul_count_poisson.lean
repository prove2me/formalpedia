-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_le_mul_count_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:15:41.34433+00:00
-- url     : https://prove2.me/submissions/ccaf0a1d-3c13-44ad-a213-1e588168af74

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma fz_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma fz_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma fz_min (A B l1 l2 v U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < l1) (h2 : 0 < l2)
    (hv : 0 < v) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    A * (U * Real.log (U / l1) - U + l1) + B * (U * Real.log (U / l2) - U + l2) ≤
      A * (v * Real.log (v / l1) - v + l1) + B * (v * Real.log (v / l2) - v + l2) := by
  set L := (A * Real.log l1 + B * Real.log l2) / (A + B) with hL
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hlogU : Real.log U = L := by rw [hU, Real.log_exp]
  have key : (A + B) * L = A * Real.log l1 + B * Real.log l2 := by
    rw [hL]; field_simp
  have hψ := fz_psi_nonneg v U hv hU0
  rw [Real.log_div hv.ne' hU0.ne', hlogU] at hψ
  rw [Real.log_div hU0.ne' h1.ne', Real.log_div hU0.ne' h2.ne', Real.log_div hv.ne' h1.ne',
    Real.log_div hv.ne' h2.ne', hlogU]
  have e : (A * (v * (Real.log v - Real.log l1) - v + l1) +
      B * (v * (Real.log v - Real.log l2) - v + l2)) -
      (A * (U * (L - Real.log l1) - U + l1) + B * (U * (L - Real.log l2) - U + l2)) =
      (A + B) * (v * (Real.log v - L) - v + U) := by
    linear_combination (v - U) * key
  nlinarith [mul_nonneg (add_pos hA hB).le hψ]

lemma fz_bound (A K l1 l2 : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hAK : 0 < A + K) (h1 : 0 < l1)
    (h2 : 0 < l2) (U : ℝ) (hU : U = Real.exp ((A * Real.log l1 + K * Real.log l2) / (A + K))) :
    A * l1 + K * l2 - (A + K) * U ≤ K * (l1 * Real.log (l1 / l2) - l1 + l2) := by
  have hψ := fz_psi_nonneg l1 l2 h1 h2
  rcases hA.eq_or_lt with hA0 | hA0
  · subst hA0
    have : U = l2 := by
      rw [hU, zero_mul, zero_add, zero_add, mul_div_cancel_left₀ _ (by linarith), Real.exp_log h2]
    rw [this]; nlinarith
  rcases hK.eq_or_lt with hK0 | hK0
  · subst hK0
    have : U = l1 := by
      rw [hU, zero_mul, add_zero, add_zero, mul_div_cancel_left₀ _ (by linarith), Real.exp_log h1]
    rw [this]; nlinarith
  have hUpos : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hlogU : (A + K) * Real.log U = A * Real.log l1 + K * Real.log l2 := by
    rw [hU, Real.log_exp]; field_simp
  have hid : A * (U * Real.log (U / l1) - U + l1) + K * (U * Real.log (U / l2) - U + l2) =
      A * l1 + K * l2 - (A + K) * U := by
    rw [Real.log_div hUpos.ne' h1.ne', Real.log_div hUpos.ne' h2.ne']
    have : U * ((A + K) * Real.log U) = U * (A * Real.log l1 + K * Real.log l2) := by rw [hlogU]
    linarith
  have hm := fz_min A K l1 l2 l1 U hA0 hK0 h1 h2 h1 hU
  rw [div_self h1.ne', Real.log_one, mul_zero, zero_sub, neg_add_cancel, mul_zero, zero_add] at hm
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx)
    (hμy : 0 < μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      gammaRate Fam (N n) (θ n) x y ≤ (N n y : ℝ≥0∞) * ENNReal.ofReal C := by
  set ψ : ℝ × ℝ → ℝ := fun q => q.1 * Real.log (q.1 / q.2) - q.1 + q.2 with hψ
  have hc : ContinuousAt ψ (μx, μy) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => q.1 / q.2) (μx, μy) :=
      continuousAt_fst.div continuousAt_snd hμy.ne'
    exact ((continuousAt_fst.mul (h1.log (div_ne_zero hμx.ne' hμy.ne'))).sub continuousAt_fst).add
      continuousAt_snd
  have hψ0 : 0 ≤ ψ (μx, μy) := fz_psi_nonneg μx μy hμx hμy
  refine ⟨ψ (μx, μy) + 1, by linarith, ?_⟩
  have e1 : ∀ᶠ n in atTop, ψ (θ n x, θ n y) < ψ (μx, μy) + 1 :=
    (hc.tendsto.comp (hθx.prodMk_nhds hθy)) (Iio_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in atTop, 0 < θ n x := hθx (Ioi_mem_nhds hμx)
  have e3 : ∀ᶠ n in atTop, 0 < θ n y := hθy (Ioi_mem_nhds hμy)
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rcases Nat.eq_zero_or_pos (N n x + N n y) with h0 | h0
  · have hs0 : N n x = 0 := by omega
    have hz0 : N n y = 0 := by omega
    unfold gammaRate
    rw [hs0, hz0]
    simp
  have hr := (gammaRate_poisson Fam hFam (N n) (θ n) x y h2 h3 h0 _ rfl).2
  rw [hr]
  apply ENNReal.ofReal_le_ofReal
  have hAK : (0 : ℝ) < (N n x : ℝ) + (N n y : ℝ) := by exact_mod_cast h0
  have hb := fz_bound (N n x : ℝ) (N n y : ℝ) (θ n x) (θ n y) (by positivity) (by positivity)
    hAK h2 h3 _ rfl
  have hK0 : (0 : ℝ) ≤ N n y := Nat.cast_nonneg _
  have : (N n y : ℝ) * ψ (θ n x, θ n y) ≤ (N n y : ℝ) * (ψ (μx, μy) + 1) :=
    mul_le_mul_of_nonneg_left h1.le hK0
  have e : ψ (θ n x, θ n y) = θ n x * Real.log (θ n x / θ n y) - θ n x + θ n y := rfl
  linarith


