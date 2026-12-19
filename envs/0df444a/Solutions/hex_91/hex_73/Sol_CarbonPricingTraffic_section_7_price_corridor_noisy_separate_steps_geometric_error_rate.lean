-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_geometric_error_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:44:45.173003+00:00
-- url     : https://prove2.me/submissions/7b372de8-9f16-4402-bc7c-be970c14bf04

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5b.hex_f2.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_time_varying_error_bound

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (C ρ : ℝ) (hρ : 0 ≤ ρ) (he : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤
        C * ρ ^ k) :
    (∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * C * n * max (Real.sqrt (1 - α * κ)) ρ ^ (n - 1)) ∧
    (0 < κ → ρ < 1 →
      Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0)) := by
  obtain ⟨-, hrate⟩ := section_7_price_corridor_noisy_separate_steps_time_varying_error_bound N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep
  set q := Real.sqrt (1 - α * κ) with hqdef
  set r := max q ρ with hr
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := le_trans hq0 (le_max_left _ _)
  have hC : 0 ≤ C := by
    have := he 0
    rw [pow_zero, mul_one] at this
    exact le_trans (Real.sqrt_nonneg _) this
  have hbound : ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      q ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + α * C * n * r ^ (n - 1) := by
    intro n
    have h1 := hrate n
    have hsum : ∑ i ∈ Finset.range n, q ^ (n - 1 - i) *
        Real.sqrt (∑ j, w j * (obs i j - Inst.totalExt (Inst.constExt g) j (xs (lam i))) ^ 2) ≤
        ∑ i ∈ Finset.range n, C * r ^ (n - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpq : q ^ (n - 1 - i) ≤ r ^ (n - 1 - i) := pow_le_pow_left₀ hq0 (le_max_left _ _) _
      have hpρ : ρ ^ i ≤ r ^ i := pow_le_pow_left₀ hρ (le_max_right _ _) _
      have hsplit : r ^ (n - 1) = r ^ (n - 1 - i) * r ^ i := by
        rw [← pow_add]; congr 1; omega
      calc q ^ (n - 1 - i) *
            Real.sqrt (∑ j, w j * (obs i j - Inst.totalExt (Inst.constExt g) j (xs (lam i))) ^ 2)
          ≤ r ^ (n - 1 - i) * (C * ρ ^ i) :=
            mul_le_mul hpq (he i) (Real.sqrt_nonneg _) (pow_nonneg hr0 _)
        _ ≤ r ^ (n - 1 - i) * (C * r ^ i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpρ hC) (pow_nonneg hr0 _)
        _ = C * r ^ (n - 1) := by rw [hsplit]; ring
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h2 := mul_le_mul_of_nonneg_left hsum hα.le
    nlinarith
  refine ⟨hbound, fun hκ0 hρ1 => ?_⟩
  have hq1 : q < 1 := by
    rw [hqdef, Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hr1 : r < 1 := max_lt hq1 hρ1
  have hA : Filter.Tendsto (fun n : ℕ => q ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j))
      Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j))
    simpa using this
  have hB : Filter.Tendsto (fun n : ℕ => α * C * n * r ^ (n - 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) Filter.atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one hr0 hr1
    have h2 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) Filter.atTop (nhds 0) := by
      have h3 := h1.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
      simp only [add_zero] at h3
      refine h3.congr fun n => ?_
      push_cast; ring
    have h4 := (h2.comp (Filter.tendsto_sub_atTop_nat 1)).const_mul (α * C)
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [Function.comp_def]
    rw [show n - 1 + 1 = n by omega]
    ring
  exact squeeze_zero (fun n => Real.sqrt_nonneg _) hbound (by simpa using hA.add hB)
