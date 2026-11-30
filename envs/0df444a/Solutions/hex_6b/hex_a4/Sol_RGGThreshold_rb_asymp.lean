-- Prove2me | solution 1 for RGGThreshold.rb_asymp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:55:16.066241+00:00
-- url     : https://prove2.me/submissions/3b9c293b-c3b3-44ef-92bf-6c284e3ab037

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory Filter

namespace RBA_asymp

/-- The pointwise estimate. -/
lemma pointwise (B : ℕ) (x p d L : ℝ) (hx : 1 ≤ x) (hL : 1 ≤ L) (hLx : L = Real.log x)
    (hp : x ^ (-(1 / 5 : ℝ)) * L ^ (B + 1) ≤ p) (hd : x ^ 3 * p ^ 3 ≤ d) :
    L ^ B * x * (x ^ (3 / 2 : ℝ) * p ^ (1 / 2 : ℝ) / d +
      (x ^ 3 * p ^ 2 + x ^ (5 / 2 : ℝ)) / d ^ (3 / 2 : ℝ) + x ^ 4 * p ^ 2 / d ^ 2) ≤
      2 / L ^ 2 + 2 * L ^ B / x ^ (1 / 10 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  set a := x ^ (1 / 10 : ℝ) with ha_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have ha1 : 1 ≤ a := Real.one_le_rpow hx (by norm_num)
  have hpow : ∀ k : ℕ, x ^ ((1 / 10 : ℝ) * k) = a ^ k := fun k => Real.rpow_mul_natCast hx0 _ k
  have hxa : x = a ^ 10 := by rw [← hpow 10]; norm_num
  have h32 : x ^ (3 / 2 : ℝ) = a ^ 15 := by rw [← hpow 15]; norm_num
  have h52 : x ^ (5 / 2 : ℝ) = a ^ 25 := by rw [← hpow 25]; norm_num
  have h15 : x ^ (-(1 / 5 : ℝ)) = 1 / a ^ 2 := by
    rw [Real.rpow_neg hx0, ← hpow 2]; norm_num
  have hLB : 1 ≤ L ^ B := one_le_pow₀ hL
  have hp0 : 0 < p := by
    refine lt_of_lt_of_le ?_ hp
    rw [h15]; positivity
  set b := p ^ (1 / 2 : ℝ) with hb_def
  have hb0 : 0 < b := Real.rpow_pos_of_pos hp0 _
  have hpb : p = b ^ 2 := by
    rw [hb_def, ← Real.rpow_mul_natCast hp0.le]; norm_num
  set u := a * b with hu_def
  have hu0 : 0 < u := mul_pos ha0 hb0
  have hu2 : L ^ (B + 1) ≤ u ^ 2 := by
    rw [h15, hpb] at hp
    have : u ^ 2 = a ^ 2 * b ^ 2 := by rw [hu_def]; ring
    rw [this]
    have ha2 : 0 < a ^ 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ha2] at hp
    linarith
  have hu1 : 1 ≤ u := by
    have : 1 ≤ u ^ 2 := le_trans (one_le_pow₀ hL) hu2
    nlinarith
  have hD0 : 0 < a ^ 30 * b ^ 6 := by positivity
  have hdd : a ^ 30 * b ^ 6 ≤ d := by
    rw [hxa, hpb] at hd; nlinarith [hd]
  have hd0 : 0 < d := lt_of_lt_of_le hD0 hdd
  have hd32 : a ^ 45 * b ^ 9 ≤ d ^ (3 / 2 : ℝ) := by
    have e : (a ^ 30 * b ^ 6) ^ (3 / 2 : ℝ) = a ^ 45 * b ^ 9 := by
      have : a ^ 30 * b ^ 6 = (a ^ 15 * b ^ 3) ^ (2 : ℕ) := by ring
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      ring
    rw [← e]
    exact Real.rpow_le_rpow hD0.le hdd (by norm_num)
  have hdd2 : (a ^ 30 * b ^ 6) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hD0.le hdd 2
  rw [h32, h52, hpb, hxa]
  -- termwise
  have t1 : a ^ 10 * (a ^ 15 * b / d) ≤ 1 / u ^ 5 := by
    calc a ^ 10 * (a ^ 15 * b / d) = a ^ 25 * b / d := by ring
      _ ≤ a ^ 25 * b / (a ^ 30 * b ^ 6) :=
          div_le_div_of_nonneg_left (by positivity) hD0 hdd
      _ = 1 / u ^ 5 := by rw [hu_def]; field_simp
  have t2 : a ^ 10 * ((a ^ 10) ^ 3 * (b ^ 2) ^ 2 / d ^ (3 / 2 : ℝ)) ≤ 1 / u ^ 5 := by
    calc a ^ 10 * ((a ^ 10) ^ 3 * (b ^ 2) ^ 2 / d ^ (3 / 2 : ℝ)) =
        a ^ 40 * b ^ 4 / d ^ (3 / 2 : ℝ) := by ring
      _ ≤ a ^ 40 * b ^ 4 / (a ^ 45 * b ^ 9) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd32
      _ = 1 / u ^ 5 := by rw [hu_def]; field_simp
  have hab : 1 ≤ a * b := hu1
  have t3 : a ^ 10 * (a ^ 25 / d ^ (3 / 2 : ℝ)) ≤ 1 / a := by
    calc a ^ 10 * (a ^ 25 / d ^ (3 / 2 : ℝ)) = a ^ 35 / d ^ (3 / 2 : ℝ) := by ring
      _ ≤ a ^ 35 / (a ^ 45 * b ^ 9) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd32
      _ = 1 / (a * (a * b) ^ 9) := by field_simp
      _ ≤ 1 / a := by
          apply div_le_div_of_nonneg_left (by norm_num) ha0
          have : 1 ≤ (a * b) ^ 9 := one_le_pow₀ hab
          nlinarith
  have t4 : a ^ 10 * ((a ^ 10) ^ 4 * (b ^ 2) ^ 2 / d ^ 2) ≤ 1 / a := by
    calc a ^ 10 * ((a ^ 10) ^ 4 * (b ^ 2) ^ 2 / d ^ 2) = a ^ 50 * b ^ 4 / d ^ 2 := by ring
      _ ≤ a ^ 50 * b ^ 4 / (a ^ 30 * b ^ 6) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdd2
      _ = 1 / (a ^ 2 * (a * b) ^ 8) := by field_simp
      _ ≤ 1 / a := by
          apply div_le_div_of_nonneg_left (by norm_num) ha0
          have : 1 ≤ (a * b) ^ 8 := one_le_pow₀ hab
          nlinarith
  have hsum : a ^ 10 * (a ^ 15 * b / d + ((a ^ 10) ^ 3 * (b ^ 2) ^ 2 + a ^ 25) / d ^ (3 / 2 : ℝ) +
      (a ^ 10) ^ 4 * (b ^ 2) ^ 2 / d ^ 2) ≤ 2 / u ^ 5 + 2 / a := by
    have : a ^ 10 * (a ^ 15 * b / d + ((a ^ 10) ^ 3 * (b ^ 2) ^ 2 + a ^ 25) / d ^ (3 / 2 : ℝ) +
      (a ^ 10) ^ 4 * (b ^ 2) ^ 2 / d ^ 2) = a ^ 10 * (a ^ 15 * b / d) +
        a ^ 10 * ((a ^ 10) ^ 3 * (b ^ 2) ^ 2 / d ^ (3 / 2 : ℝ)) +
        a ^ 10 * (a ^ 25 / d ^ (3 / 2 : ℝ)) + a ^ 10 * ((a ^ 10) ^ 4 * (b ^ 2) ^ 2 / d ^ 2) := by
      ring
    rw [this]
    refine le_trans (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) (le_of_eq ?_)
    ring
  have hLu : L ^ B / u ^ 5 ≤ 1 / L ^ 2 := by
    have hu4 : L ^ (2 * B + 2) ≤ u ^ 4 := by
      have : u ^ 4 = (u ^ 2) ^ 2 := by ring
      rw [this, show 2 * B + 2 = (B + 1) * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hu2 2
    have hu54 : u ^ 4 ≤ u ^ 5 := pow_le_pow_right₀ hu1 (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : L ^ B * L ^ 2 = L ^ (B + 2) := by ring
    calc L ^ B * L ^ 2 = L ^ (B + 2) := this
      _ ≤ L ^ (2 * B + 2) := pow_le_pow_right₀ hL (by omega)
      _ ≤ u ^ 5 := le_trans hu4 hu54
      _ = 1 * u ^ 5 := by ring
  calc L ^ B * a ^ 10 * (a ^ 15 * b / d + ((a ^ 10) ^ 3 * (b ^ 2) ^ 2 + a ^ 25) / d ^ (3 / 2 : ℝ) +
      (a ^ 10) ^ 4 * (b ^ 2) ^ 2 / d ^ 2) ≤ L ^ B * (2 / u ^ 5 + 2 / a) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (L ^ B / u ^ 5) + 2 * L ^ B / a := by ring
    _ ≤ 2 / L ^ 2 + 2 * L ^ B / a := by
        have := hLu; rw [div_eq_mul_one_div 2 (L ^ 2)]; linarith

end RBA_asymp

theorem solution (C : ℝ) (B : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ (B + 1) ≤ p → p ≤ 1 →
    ∀ d : ℕ, (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    C * Real.log n ^ B * n * RGGThreshold.Rerr n d p ≤ δ := by
  set K := |C| + 1 with hK
  have hK0 : 0 < K := by positivity
  -- eventual conditions on n
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun x : ℝ => Real.log x ^ (B : ℝ) / x ^ (1 / 10 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
  have hlo' := hlo.comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n := hlog.eventually_ge_atTop 1
  have e2 : ∀ᶠ n : ℕ in atTop, 4 * K / δ ≤ Real.log n ^ 2 :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0) |>.comp hlog).eventually_ge_atTop _
  have e3 : ∀ᶠ n : ℕ in atTop, Real.log n ^ (B : ℝ) / (n : ℝ) ^ (1 / 10 : ℝ) ≤ δ / (4 * K) :=
    hlo'.eventually (ge_mem_nhds (by positivity))
  have e4 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((e1.and e2).and e3).and e4)
  refine ⟨N, fun n hn p hp _ d hd => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hN n hn
  set L := Real.log n
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast h4
  have hpw := RBA_asymp.pointwise B n p d L hx h1 rfl hp hd
  have hR0 : 0 ≤ L ^ B * (n : ℝ) * RGGThreshold.Rerr n d p := by
    have hL0 : 0 ≤ L := by linarith
    have hp0 : 0 ≤ p := by
      refine le_trans ?_ hp; positivity
    unfold RGGThreshold.Rerr; positivity
  have hrp : L ^ (B : ℝ) = L ^ B := Real.rpow_natCast L B
  rw [hrp] at h3
  have hb : L ^ B * n * RGGThreshold.Rerr n d p ≤ 2 / L ^ 2 + 2 * L ^ B / (n : ℝ) ^ (1 / 10 : ℝ) := by
    unfold RGGThreshold.Rerr; exact hpw
  have hL2 : 0 < L ^ 2 := by positivity
  have hq1 : 2 / L ^ 2 ≤ δ / (2 * K) := by
    rw [div_le_div_iff₀ hL2 (by positivity)]
    rw [div_le_iff₀ hδ] at h2; nlinarith
  have hq2 : 2 * L ^ B / (n : ℝ) ^ (1 / 10 : ℝ) ≤ δ / (2 * K) := by
    rw [mul_div_assoc]
    calc 2 * (L ^ B / (n : ℝ) ^ (1 / 10 : ℝ)) ≤ 2 * (δ / (4 * K)) := by linarith
      _ = δ / (2 * K) := by field_simp; ring
  calc C * L ^ B * n * RGGThreshold.Rerr n d p = C * (L ^ B * n * RGGThreshold.Rerr n d p) := by ring
    _ ≤ K * (L ^ B * n * RGGThreshold.Rerr n d p) := by
        apply mul_le_mul_of_nonneg_right _ hR0
        have := le_abs_self C; linarith
    _ ≤ K * (δ / (2 * K) + δ / (2 * K)) := by
        apply mul_le_mul_of_nonneg_left _ hK0.le; linarith
    _ = δ := by field_simp; ring
