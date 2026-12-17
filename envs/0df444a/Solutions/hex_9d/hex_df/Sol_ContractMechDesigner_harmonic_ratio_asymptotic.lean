-- Prove2me | solution 1 for ContractMechDesigner.harmonic_ratio_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:08:12.253185+00:00
-- url     : https://prove2.me/submissions/bc470b3a-fa7e-4359-b502-90d6e5d39aa2

import Mathlib

open Real Filter Topology

namespace CMDAux

theorem asymp_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ))⁻¹ *
          (1 - (1 - q / Real.exp ((harmonic n : ℝ) - Real.log (harmonic n : ℝ) + 1)) ^ n)⁻¹ ≤
        1 + C * (Real.log (Real.log n) / Real.log n) := by
  set c := q / Real.exp 2 with hc
  have hc0 : 0 < c := by positivity
  have h1 : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ c := by
    have := (isLittleO_log_rpow_atTop hc0).def (c := 1) one_pos
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hx
    exact (le_abs_self _).trans (hx.trans (le_of_eq (abs_of_nonneg
      (Real.rpow_nonneg (by linarith) _))))
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop (3 : ℝ))))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max X 3 ≤ N := exists_nat_ge _
  refine ⟨6, N, ?_, fun n hn => ?_⟩
  · exact_mod_cast (le_max_right X 3).trans hN
  have hnX : X ≤ (n : ℝ) := (le_max_left _ _).trans (hN.trans (by exact_mod_cast hn))
  obtain ⟨hE1, hE3, hn3⟩ := hX n hnX
  have hnpos : (0 : ℝ) < n := by linarith
  set L := Real.log n with hLdef
  set H := (harmonic n : ℝ) with hHdef
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hL2 : 2 ≤ L := he1.trans hE1
  have hLpos : 0 < L := by linarith
  have hLH : L ≤ H := by
    have h := log_add_one_le_harmonic n
    have : Real.log n ≤ Real.log ↑(n + 1) :=
      Real.log_le_log hnpos (by push_cast; linarith)
    exact this.trans h
  have hHL : H ≤ 1 + L := harmonic_le_one_add_log n
  have hHpos : 0 < H := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hE1
  set ε := Real.log L / L with hεdef
  have hε0 : 0 ≤ ε := div_nonneg (by linarith) hLpos.le
  have hε1 : ε ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (x := L / Real.exp 1) (by positivity)
    rw [Real.log_div hLpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    rw [hεdef, div_le_iff₀ hLpos]
    have : L / Real.exp 1 ≤ L / 2 := div_le_div_of_nonneg_left hLpos.le (by norm_num) he1
    linarith
  have hεL : 1 / L ≤ ε := by
    rw [hεdef]; exact div_le_div_of_nonneg_right hlogL hLpos.le
  -- first factor
  have hA : Real.log H / H ≤ ε :=
    Real.log_div_self_antitoneOn (Set.mem_Ici.2 hE1) (Set.mem_Ici.2 (hE1.trans hLH)) hLH
  have hfac1 : (1 - Real.log H / H)⁻¹ ≤ (1 - ε)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  -- second factor
  set p := q / Real.exp (H - Real.log H + 1) with hp
  have hexp : Real.exp (H - Real.log H + 1) = Real.exp (H + 1) / H := by
    rw [show H - Real.log H + 1 = (H + 1) - Real.log H by ring, Real.exp_sub,
      Real.exp_log hHpos]
  have hp' : p = q * H / Real.exp (H + 1) := by
    rw [hp, hexp]; field_simp
  have hp0 : 0 ≤ p := by rw [hp']; positivity
  have hp1 : p ≤ 1 := by
    rw [hp', div_le_one (Real.exp_pos _)]
    have h := Real.add_one_le_exp H
    have h' : Real.exp H ≤ Real.exp (H + 1) := Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hpL : c * L ≤ n * p := by
    have hb : Real.exp (H + 1) ≤ Real.exp 2 * n := by
      calc Real.exp (H + 1) ≤ Real.exp (L + 2) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 2 * n := by rw [Real.exp_add, Real.exp_log hnpos]; ring
    have h2 : q * L ≤ q * H := mul_le_mul_of_nonneg_left hLH hq0.le
    have h4 : q * L / (Real.exp 2 * n) ≤ p := by
      rw [hp']; exact div_le_div₀ (by positivity) h2 (by positivity) hb
    have h5 : c * L = n * (q * L / (Real.exp 2 * n)) := by
      rw [hc]; field_simp
    rw [h5]; exact mul_le_mul_of_nonneg_left h4 hnpos.le
  have hpow : (1 - p) ^ n ≤ ε := by
    calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) n
      _ = Real.exp (-(n * p)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(c * L)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / (n : ℝ) ^ c := by
          rw [Real.rpow_def_of_pos hnpos, Real.exp_neg, one_div, ← hLdef, mul_comm L c]
      _ ≤ 1 / L := one_div_le_one_div_of_le hLpos hE3
      _ ≤ ε := hεL
  have hfac2 : (1 - (1 - p) ^ n)⁻¹ ≤ (1 - ε)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hfin : (1 - ε)⁻¹ * (1 - ε)⁻¹ ≤ 1 + 6 * ε := by
    have hpos : 0 < 1 - ε := by linarith
    rw [← mul_inv, inv_le_iff_one_le_mul₀ (by positivity)]
    have := mul_nonneg (mul_nonneg hε0 (by linarith : (0:ℝ) ≤ 1 - 2 * ε))
      (by linarith : (0:ℝ) ≤ 4 - 3 * ε)
    nlinarith
  calc (1 - Real.log H / H)⁻¹ * (1 - (1 - p) ^ n)⁻¹ ≤ (1 - ε)⁻¹ * (1 - ε)⁻¹ :=
        mul_le_mul hfac1 hfac2 (inv_nonneg.2 (by linarith)) (inv_nonneg.2 (by linarith))
    _ ≤ 1 + 6 * ε := hfin

end CMDAux


open Real

theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ C : ℝ, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ))⁻¹ *
          (1 - (1 - q / Real.exp ((harmonic n : ℝ) - Real.log (harmonic n : ℝ) + 1)) ^ n)⁻¹ ≤
        1 + C * (Real.log (Real.log n) / Real.log n) :=
  CMDAux.asymp_bound q hq0 hq1
