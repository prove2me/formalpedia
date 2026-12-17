-- Prove2me | solution 1 for TeleDriving.AsymLimited.appD1_piTilde
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:04:32.310651+00:00
-- url     : https://prove2.me/submissions/64b13475-57d5-4011-8138-ada26fd367ce

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
import Definitions.hex_a0.hex_6a.Def_TeleDriving_AsymLimited_Aux
set_option autoImplicit false
namespace TeleDriving.AsymLimited
open TeleDriving.ScarceFleet

lemma mu_pos (s : ℝ) (hs : 0 < s) (m : ℕ) (q : ℝ) (hq : q ≤ m) :
    0 < muBesbes s m q ∧ muBesbes s m q < 1 / s := by
  unfold muBesbes
  have hx : 0 < ((m:ℝ) - q + 1) := by linarith
  have h1 : 0 < s / Real.sqrt ((m:ℝ) - q + 1) := div_pos hs (Real.sqrt_pos.2 hx)
  constructor
  · positivity
  · apply one_div_lt_one_div_of_lt hs; linarith

lemma Hinv (s lam : ℝ) (hl : 0 < lam) (hs : 0 < s) (m : ℕ) (q : ℝ) (hq0 : 0 < q) (hq : q ≤ m) :
    0 < rho (muBesbes s) lam m q ∧
    1 / rho (muBesbes s) lam m q = q * muBesbes s m q / lam ∧
    1 / rho (muBesbes s) lam m q < q / (lam * s) := by
  obtain ⟨h1, h2⟩ := mu_pos s hs m q hq
  have e : 1 / rho (muBesbes s) lam m q = q * muBesbes s m q / lam := by
    unfold rho; rw [one_div_div]
  refine ⟨by unfold rho; positivity, e, ?_⟩
  rw [e, div_lt_div_iff₀ hl (by positivity)]
  have : q * muBesbes s m q < q * (1 / s) := mul_lt_mul_of_pos_left h2 hq0
  calc q * muBesbes s m q * (lam * s) < q * (1 / s) * (lam * s) := by
        apply mul_lt_mul_of_pos_right this (by positivity)
    _ = q * lam := by field_simp

lemma weight_succ (mu : ℕ → ℝ → ℝ) (lam : ℝ) (m i : ℕ) :
    weight mu lam m (i+1) = weight mu lam m i * rho mu lam m ((i+1 : ℕ) : ℝ) := by
  unfold weight; rw [Finset.prod_Icc_succ_top (by omega)]


lemma part1 (s alpha lam : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (hl : 0 < lam)
    (h2 : 2 ≤ mLam alpha s lam) :
    piTilde s alpha lam < piMN (muBesbes s) lam (mLam alpha s lam) (mLam alpha s lam) (mLam alpha s lam) := by
  set m := mLam alpha s lam with hm
  have hmle : (m:ℝ) ≤ alpha * lam * s := Nat.floor_le (by positivity)
  set ρ : ℕ → ℝ := fun k => rho (muBesbes s) lam m (k:ℝ) with hρ
  have hρpos : ∀ k, 1 ≤ k → k ≤ m → 0 < ρ k := fun k hk1 hk =>
    (Hinv s lam hl hs m k (by exact_mod_cast hk1) (by exact_mod_cast hk)).1
  have hH : ∀ k, 1 ≤ k → k ≤ m → 1 / ρ k < alpha := fun k hk1 hk => by
    have := (Hinv s lam hl hs m k (by exact_mod_cast hk1) (by exact_mod_cast hk)).2.2
    refine lt_of_lt_of_le this ?_
    rw [div_le_iff₀ (by positivity)]
    have : (k:ℝ) ≤ m := by exact_mod_cast hk
    nlinarith
  set w : ℕ → ℝ := fun i => weight (muBesbes s) lam m i with hw
  have hwsucc : ∀ i, w (i+1) = w i * ρ (i+1) := fun i => weight_succ _ _ _ _
  have hw0 : w 0 = 1 := by simp [hw, weight]
  have hwpos : ∀ i, i ≤ m → 0 < w i := by
    intro i
    induction i with
    | zero => intro _; rw [hw0]; norm_num
    | succ i ih => intro hi; rw [hwsucc]; exact mul_pos (ih (by omega)) (hρpos _ (by omega) hi)
  have hwm := hwpos m le_rfl
  -- Q bounds
  set Hm : ℝ := 1 / ρ m with hHm
  have hHmpos : 0 < Hm := by rw [hHm]; exact one_div_pos.2 (hρpos m (by omega) le_rfl)
  have key : ∀ d, d < m → w (m-1-d) / w m ≤ Hm * alpha ^ d ∧ (1 ≤ d → w (m-1-d) / w m < Hm * alpha ^ d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have e : w m = w (m-1) * ρ m := by
        have := hwsucc (m-1); rwa [show m-1+1 = m by omega] at this
      have : w (m-1-0) / w m = Hm := by
        rw [Nat.sub_zero, hHm, e]
        have := hρpos m (by omega) le_rfl
        have := hwpos (m-1) (by omega)
        field_simp
      refine ⟨by rw [this]; simp, by intro h; omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨ih1, _⟩ := ih (by omega)
      have e : w (m-1-d) = w (m-1-(d+1)) * ρ (m-1-d) := by
        have := hwsucc (m-1-(d+1)); rwa [show m-1-(d+1)+1 = m-1-d by omega] at this
      have hρ1 := hρpos (m-1-d) (by omega) (by omega)
      have hq : w (m-1-(d+1)) / w m = (w (m-1-d) / w m) * (1 / ρ (m-1-d)) := by
        rw [e]; field_simp
      have hHk := hH (m-1-d) (by omega) (by omega)
      have hQpos : 0 < w (m-1-d) / w m := div_pos (hwpos _ (by omega)) hwm
      have hHpos : 0 < 1 / ρ (m-1-d) := one_div_pos.2 hρ1
      have hap : 0 < alpha ^ d := pow_pos ha0 d
      have : w (m-1-(d+1)) / w m < Hm * alpha ^ (d+1) := by
        rw [hq, pow_succ]
        calc (w (m-1-d) / w m) * (1 / ρ (m-1-d)) < (w (m-1-d) / w m) * alpha :=
              mul_lt_mul_of_pos_left hHk hQpos
          _ ≤ (Hm * alpha ^ d) * alpha := mul_le_mul_of_nonneg_right ih1 ha0.le
          _ = Hm * (alpha ^ d * alpha) := by ring
      exact ⟨this.le, fun _ => this⟩
  -- sums
  have hD : 1 + ∑ i ∈ Finset.Icc 1 m, weight (muBesbes s) lam m i = ∑ i ∈ Finset.range (m+1), w i := by
    rw [Finset.sum_range_succ', hw0, add_comm]
    congr 1
    rw [show Finset.Icc 1 m = Finset.Ico 1 (m+1) from rfl, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.succ_sub_one, hw]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm]
  have hQ : (∑ i ∈ Finset.range (m+1), w i) / w m < 1 + Hm * ∑ i ∈ Finset.range m, alpha ^ i := by
    rw [Finset.sum_range_succ, add_div, div_self hwm.ne', add_comm, Finset.mul_sum, Finset.sum_div]
    refine add_lt_add_of_le_of_lt le_rfl ?_
    rw [← Finset.sum_range_reflect (fun i => w i / w m) m]
    apply Finset.sum_lt_sum
    · intro d hd
      have := (key d (Finset.mem_range.1 hd)).1
      simpa using this
    · refine ⟨1, Finset.mem_range.2 (by omega), ?_⟩
      have := (key 1 (by omega)).2 le_rfl
      simpa using this
  unfold piTilde piMN
  have hsum : ∑ i ∈ Finset.range m, 1 / (rho (muBesbes s) lam m (m:ℝ) * (1 / alpha) ^ i)
      = Hm * ∑ i ∈ Finset.range m, alpha ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hHm, hρ]
    rw [one_div_pow, mul_one_div, one_div_div]
    ring
  rw [hsum]
  show 1 / (1 + Hm * ∑ i ∈ Finset.range m, alpha ^ i) < w m / (1 + ∑ i ∈ Finset.Icc 1 m, weight (muBesbes s) lam m i)
  rw [hD]
  have hDpos : 0 < ∑ i ∈ Finset.range (m+1), w i :=
    Finset.sum_pos (fun i hi => hwpos i (by have := Finset.mem_range.1 hi; omega)) ⟨0, by simp⟩
  have hSpos : 0 < 1 + Hm * ∑ i ∈ Finset.range m, alpha ^ i := by positivity
  rw [div_lt_div_iff₀ hSpos hDpos]
  rw [div_lt_iff₀ hwm] at hQ
  linarith


lemma piTilde_eq (s alpha lam : ℝ) :
    piTilde s alpha lam = 1 / (1 + (1 / rho (muBesbes s) lam (mLam alpha s lam) (mLam alpha s lam : ℝ)) *
      ∑ i ∈ Finset.range (mLam alpha s lam), alpha ^ i) := by
  unfold piTilde
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_div_pow, mul_one_div, one_div_div]
  ring

lemma part2 (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    Filter.Tendsto (piTilde s alpha) Filter.atTop
      (nhds ((2 * (1 / alpha) - 2) / (2 * (1 / alpha) - 1))) := by
  have hx : Filter.Tendsto (fun lam : ℝ => alpha * lam * s) Filter.atTop Filter.atTop := by
    have : Filter.Tendsto (fun lam : ℝ => (alpha * s) * lam) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
    refine this.congr (fun lam => by ring)
  have hfl := tendsto_nat_floor_div_atTop.comp hx
  have hm : Filter.Tendsto (fun lam : ℝ => mLam alpha s lam) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp hx
  have hH : Filter.Tendsto (fun lam : ℝ =>
      1 / rho (muBesbes s) lam (mLam alpha s lam) (mLam alpha s lam : ℝ)) Filter.atTop (nhds (alpha / 2)) := by
    have h1 : Filter.Tendsto (fun lam : ℝ => (((⌊alpha * lam * s⌋₊ : ℕ) : ℝ) / (alpha * lam * s)) * (alpha / 2))
        Filter.atTop (nhds (1 * (alpha / 2))) := hfl.mul_const _
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with lam hl
    have hmu : muBesbes s (mLam alpha s lam) ((mLam alpha s lam : ℕ) : ℝ) = 1 / (2 * s) := by
      unfold muBesbes; simp; ring_nf
    unfold mLam at *
    rw [show rho (muBesbes s) lam ⌊alpha * lam * s⌋₊ (⌊alpha * lam * s⌋₊ : ℝ)
      = lam / ((⌊alpha * lam * s⌋₊ : ℝ) * (1 / (2 * s))) from by unfold rho; rw [hmu]]
    have : (alpha * lam * s) ≠ 0 := by positivity
    by_cases h0 : (⌊alpha * lam * s⌋₊ : ℝ) = 0
    · simp [h0]
    · field_simp
  have hS : Filter.Tendsto (fun lam : ℝ => ∑ i ∈ Finset.range (mLam alpha s lam), alpha ^ i)
      Filter.atTop (nhds (1 - alpha)⁻¹) :=
    (hasSum_geometric_of_lt_one ha0.le ha1).tendsto_sum_nat.comp hm
  have hT := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (hH.mul hS)) (by
      have : 0 < 1 - alpha := by linarith
      positivity)
  have e : (1:ℝ) / (1 + alpha / 2 * (1 - alpha)⁻¹) = (2 * (1 / alpha) - 2) / (2 * (1 / alpha) - 1) := by
    have : 1 - alpha ≠ 0 := by linarith
    have h2 : 2 - alpha ≠ 0 := by linarith
    have h3 : 2 * (1 / alpha) - 1 ≠ 0 := by
      have : 1 < 1 / alpha := by rw [lt_div_iff₀ ha0]; linarith
      linarith
    field_simp
    ring_nf
    linear_combination (inv_mul_cancel₀ h2)
  rw [e] at hT
  refine hT.congr (fun lam => ?_)
  rw [piTilde_eq]; rfl

theorem main (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    (∀ᶠ lam in Filter.atTop,
      piTilde s alpha lam <
        TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam)) ∧
    Filter.Tendsto (piTilde s alpha) Filter.atTop
      (nhds ((2 * (1 / alpha) - 2) / (2 * (1 / alpha) - 1))) := by
  refine ⟨?_, part2 s alpha hs ha0 ha1⟩
  have hx : Filter.Tendsto (fun lam : ℝ => alpha * lam * s) Filter.atTop Filter.atTop := by
    have : Filter.Tendsto (fun lam : ℝ => (alpha * s) * lam) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
    refine this.congr (fun lam => by ring)
  have hm : Filter.Tendsto (fun lam : ℝ => mLam alpha s lam) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp hx
  filter_upwards [Filter.eventually_gt_atTop 0, hm.eventually (Filter.eventually_ge_atTop 2)] with lam hl h2
  exact part1 s alpha lam hs ha0 hl h2

end TeleDriving.AsymLimited

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    (∀ᶠ lam in Filter.atTop,
      TeleDriving.AsymLimited.piTilde s alpha lam <
        TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam)) ∧
    Filter.Tendsto (TeleDriving.AsymLimited.piTilde s alpha) Filter.atTop
      (nhds ((2 * (1 / alpha) - 2) / (2 * (1 / alpha) - 1))) :=
  TeleDriving.AsymLimited.main s alpha hs ha0 ha1
