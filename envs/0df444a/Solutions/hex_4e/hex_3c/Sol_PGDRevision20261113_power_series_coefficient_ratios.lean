-- Prove2me | solution 1 for PGDRevision20261113.power_series_coefficient_ratios
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T22:13:59.742057+00:00
-- url     : https://prove2.me/submissions/d1478814-478f-40e2-8ac3-dfd2b3135d53

import Definitions.hex_49.hex_df.Def_PGDRevision20261113_Series
import Mathlib

namespace PGDSol

open PGDRevision20261113 Filter Topology Finset

/-- The binomial coefficient of `(1 - x)^{-c}`: `(c)_n / n!`. -/
noncomputable def e (c : ℝ) (n : ℕ) : ℝ := (∏ j ∈ range n, (c + (j : ℝ))) / (n.factorial : ℝ)

theorem asc_eval (c : ℝ) (n : ℕ) : (ascPochhammer ℝ n).eval c = ∏ j ∈ range n, (c + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, prod_range_succ]
    simp

theorem choose_eq (c : ℝ) (n : ℕ) : Ring.choose (c + n - 1) n = e c n := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, show c + n - 1 - n + 1 = c by ring, asc_eval, e, smul_eq_mul,
    div_eq_inv_mul]

theorem ser (c t : ℝ) (ht : |t| < 1) : HasSum (fun n => e c n * t ^ n) (1 / (1 - t) ^ c) := by
  have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_0_eq_abs]
    exact ENNReal.ofReal_lt_one.2 ht
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero c).hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, choose_eq] at h
  exact h

theorem dpos (c : ℝ) (hc : 0 < c) (n : ℕ) : 0 < powerSeriesCoefficient c n := by
  unfold powerSeriesCoefficient
  apply div_pos (prod_pos fun j _ => by positivity) (by positivity)

theorem dsucc (c : ℝ) (m : ℕ) : powerSeriesCoefficient c (m + 1) =
    powerSeriesCoefficient c m * ((c + 2 * m) * (c + 2 * m + 1) / ((2 * m + 1) * (2 * m + 2))) := by
  unfold powerSeriesCoefficient
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ,
    Nat.factorial_succ, Nat.factorial_succ]
  have h1 : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The explicit ratio `R m = r_{m+1}`. -/
noncomputable def R (c : ℝ) (m : ℕ) : ℝ := (c + 2 * m) * (c + 2 * m + 1) / ((2 * m + 1) * (2 * m + 2))

theorem ratio (c : ℝ) (hc : 0 < c) (m : ℕ) : coefficientRatio c (m + 1) = R c m := by
  unfold coefficientRatio
  rw [Nat.add_sub_cancel, dsucc, mul_div_cancel_left₀ _ (dpos c hc m).ne', R]

theorem R_lt (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (m : ℕ) : R c m < R c (m + 1) := by
  unfold R
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  set s : ℝ := 2 * m with hs
  have hs0 : 0 ≤ s := by positivity
  have key : (c + 2 * (m + 1)) * (c + 2 * (m + 1) + 1) * ((2 * m + 1) * (2 * m + 2)) -
      (c + 2 * m) * (c + 2 * m + 1) * ((2 * (m + 1) + 1) * (2 * (m + 1) + 2)) =
      (1 - c) * (4 * s ^ 2 + 16 * s + 12 + c * (4 * s + 10)) := by
    rw [hs]; ring
  have : 0 < (1 - c) * (4 * s ^ 2 + 16 * s + 12 + c * (4 * s + 10)) :=
    mul_pos (by linarith) (by positivity)
  linarith

theorem R_le_one (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (m : ℕ) : R c m ≤ 1 := by
  unfold R
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [div_le_one (by positivity)]
  apply mul_le_mul <;> nlinarith

theorem R_ge (c : ℝ) (hc : 0 < c) (m : ℕ) : 1 - 1 / ((m + 1 : ℕ) : ℝ) ≤ R c m := by
  unfold R
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  rw [show (1 : ℝ) - 1 / (m + 1) = m / (m + 1) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hc (show (0 : ℝ) < m + 1 by positivity)]

theorem even_series (c u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ => powerSeriesCoefficient c n * u ^ n) (powerCurvature c (Real.sqrt u)) := by
  obtain ⟨hu0, hu1⟩ := hu
  set t := Real.sqrt u with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg u
  have ht1 : t < 1 := by
    rw [ht, Real.sqrt_lt' one_pos]; simpa using hu1
  have htu : t ^ 2 = u := Real.sq_sqrt hu0
  have h1 := ser c t (by rw [abs_of_nonneg ht0]; exact ht1)
  have h2 := ser c (-t) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1)
  have h3 := (h1.add h2).div_const 2
  have hval : (1 / (1 - t) ^ c + 1 / (1 - -t) ^ c) / 2 = powerCurvature c t := by
    unfold powerCurvature
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), sub_neg_eq_add]
    simp only [one_div]
    ring
  rw [hval] at h3
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  rw [← hinj.hasSum_iff] at h3
  · have hfun : ((fun i => (e c i * t ^ i + e c i * (-t) ^ i) / 2) ∘ fun k => 2 * k) =
        (fun n : ℕ => powerSeriesCoefficient c n * u ^ n) := by
      funext k
      simp only [Function.comp_apply]
      rw [show (-t) ^ (2 * k) = t ^ (2 * k) from (Even.neg_pow ⟨k, by ring⟩ t), pow_mul, htu]
      unfold e powerSeriesCoefficient
      ring
    rw [hfun] at h3
    exact h3
  · intro n hn
    have hodd : Odd n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | h
      · exact absurd ⟨k, by simp only; omega⟩ hn
      · exact h
    rw [Odd.neg_pow hodd]
    ring

end PGDSol

open PGDRevision20261113 Filter Topology in
theorem solution : PowerSeriesCoefficientRatiosClaim := by
  intro c hc hc1
  have hr : ∀ n : ℕ, 1 ≤ n → coefficientRatio c n = PGDSol.R c (n - 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [PGDSol.ratio c hc, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, PGDSol.even_series c, ?_⟩
  · simp [powerSeriesCoefficient]
  · rw [PGDSol.ratio c hc 0, PGDSol.R]; push_cast; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [PGDSol.ratio c hc, PGDSol.R]
    push_cast
    congr 1 <;> ring
  · have hS : StrictMono (PGDSol.R c) := strictMono_nat_of_lt_succ (PGDSol.R_lt c hc hc1)
    intro a ha b hb hab
    rw [hr a ha, hr b hb]
    exact hS (by simp only [Set.mem_Ici] at ha hb; omega)
  · have hlow : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [PGDSol.ratio c hc]
      exact PGDSol.R_ge c hc m
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [PGDSol.ratio c hc]
      exact PGDSol.R_le_one c hc hc1 m
  · intro a u _ _ hu
    have H := PGDSol.even_series c u hu
    set K := powerCurvature c (Real.sqrt u)
    have H1 := (hasSum_nat_add_iff' 1).mpr H
    have H2 := H.mul_left (a * u)
    have H3 := H1.sub H2
    have h0 : ∑ i ∈ Finset.range 1, powerSeriesCoefficient c i * u ^ i = 1 := by
      simp [powerSeriesCoefficient]
    rw [h0] at H3
    have hfun : (fun n : ℕ => powerSeriesCoefficient c n * (coefficientRatio c (n + 1) - a) *
        u ^ (n + 1)) = (fun n : ℕ => powerSeriesCoefficient c (n + 1) * u ^ (n + 1) -
          a * u * (powerSeriesCoefficient c n * u ^ n)) := by
      funext n
      have hd : powerSeriesCoefficient c n * coefficientRatio c (n + 1) =
          powerSeriesCoefficient c (n + 1) := by
        unfold coefficientRatio
        rw [Nat.add_sub_cancel, mul_div_cancel₀ _ (PGDSol.dpos c hc n).ne']
      rw [mul_sub, hd, pow_succ]
      ring
    rw [hfun, show (1 - a * u) * K - 1 = K - 1 - a * u * K by ring]
    exact H3
