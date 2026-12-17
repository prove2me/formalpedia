-- Prove2me | solution 1 for TeleDriving.AsymRich.footnote14
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:04:20.710164+00:00
-- url     : https://prove2.me/submissions/a0b41aa1-7dc8-45b8-8668-223ad043fcd7

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymRich
open TeleDriving.ScarceFleet

lemma rho_formula (s lam : ℝ) (hs : 0 < s) (m : ℕ) (k : ℝ) :
    rho (muBesbes s) lam m k = (lam * s / k) * (1 + 1 / Real.sqrt ((m : ℝ) - k + 1)) := by
  unfold rho muBesbes
  have h : 0 < s / Real.sqrt ((m : ℝ) - k + 1) + s := by
    have : 0 ≤ s / Real.sqrt ((m : ℝ) - k + 1) := div_nonneg hs.le (Real.sqrt_nonneg _)
    linarith
  rw [mul_one_div, div_div_eq_mul_div]
  ring

lemma weight_decay (mu : ℕ → ℝ → ℝ) (lam : ℝ) (m j : ℕ) (r : ℝ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < rho mu lam m (k : ℝ))
    (hr : ∀ k : ℕ, j < k → rho mu lam m (k : ℝ) ≤ r) :
    ∀ d : ℕ, weight mu lam m (j + d) ≤ weight mu lam m j * r ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hw : 0 ≤ weight mu lam m (j + d) := by
      unfold weight
      exact Finset.prod_nonneg (fun k hk => (hpos k (Finset.mem_Icc.mp hk).1).le)
    have hstep : weight mu lam m (j + (d + 1)) = weight mu lam m (j + d) * rho mu lam m ((j + d + 1 : ℕ) : ℝ) := by
      unfold weight
      rw [← add_assoc, Finset.prod_Icc_succ_top (by omega)]
    rw [hstep]
    have h1 := hr (j + d + 1) (by omega)
    have hwj : 0 ≤ weight mu lam m j := by
      unfold weight
      exact Finset.prod_nonneg (fun k hk => (hpos k (Finset.mem_Icc.mp hk).1).le)
    have hr0 : 0 ≤ r := le_trans (hpos (j+d+1) (by omega)).le h1
    calc weight mu lam m (j + d) * rho mu lam m ((j + d + 1 : ℕ) : ℝ)
        ≤ (weight mu lam m j * r ^ d) * r := by
          apply mul_le_mul ih h1 (hpos (j+d+1) (by omega)).le (mul_nonneg hwj (pow_nonneg hr0 d))
      _ = weight mu lam m j * r ^ (d + 1) := by ring

lemma pi_bound (mu : ℕ → ℝ → ℝ) (lam : ℝ) (m j i : ℕ) (r : ℝ) (hj : 1 ≤ j) (hji : j ≤ i)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < rho mu lam m (k : ℝ))
    (hr : ∀ k : ℕ, j < k → rho mu lam m (k : ℝ) ≤ r) :
    0 ≤ piMN mu lam m i i ∧ piMN mu lam m i i ≤ r ^ (i - j) := by
  have hwpos : ∀ n : ℕ, 0 < weight mu lam m n := fun n =>
    Finset.prod_pos (fun k hk => hpos k (Finset.mem_Icc.mp hk).1)
  have hS : 0 ≤ ∑ t ∈ Finset.Icc 1 i, weight mu lam m t :=
    Finset.sum_nonneg (fun t _ => (hwpos t).le)
  have hSj : weight mu lam m j ≤ ∑ t ∈ Finset.Icc 1 i, weight mu lam m t :=
    Finset.single_le_sum (f := fun t => weight mu lam m t) (fun t _ => (hwpos t).le)
      (Finset.mem_Icc.mpr ⟨hj, hji⟩)
  have hden : 0 < 1 + ∑ t ∈ Finset.Icc 1 i, weight mu lam m t := by linarith
  refine ⟨div_nonneg (hwpos i).le hden.le, ?_⟩
  unfold piMN
  have hd := weight_decay mu lam m j r hpos hr (i - j)
  rw [show j + (i - j) = i by omega] at hd
  rw [div_le_iff₀ hden, mul_comm (r ^ (i - j))]
  have hwj := hwpos j
  have hrp : 0 ≤ r ^ (i - j) := by
    have : 0 < r := lt_of_lt_of_le (hpos (j+1) (by omega)) (hr (j+1) (by omega))
    positivity
  calc weight mu lam m i ≤ weight mu lam m j * r ^ (i - j) := hd
    _ ≤ (1 + ∑ t ∈ Finset.Icc 1 i, weight mu lam m t) * r ^ (i - j) :=
        mul_le_mul_of_nonneg_right (by linarith) hrp


lemma rho_small (s alpha delta lam : ℝ) (hs : 0 < s) (ha : 2 < alpha) (hd0 : 0 < delta)
    (hl : 0 < lam) (hlam : 2 * (16 / delta ^ 2) / (alpha - 2) ≤ lam * s) (m : ℕ)
    (hm : alpha * lam * s - 1 ≤ (m : ℝ)) (k : ℕ) (hk : (1 + delta / 2) * lam * s < (k : ℝ)) :
    rho (muBesbes s) lam m (k : ℝ) ≤
      max ((1 + delta / 4) / (1 + delta / 2)) (2 / ((alpha + 2) / 2)) := by
  rw [rho_formula s lam hs]
  have hls : 0 < lam * s := mul_pos hl hs
  have hkpos : 0 < (k : ℝ) := by
    have : 0 < (1 + delta / 2) * lam * s := by positivity
    linarith
  have hx0 : 0 ≤ lam * s / (k : ℝ) := by positivity
  have hfac : 1 / Real.sqrt ((m : ℝ) - k + 1) ≤ 1 := by
    by_cases hkm : k ≤ m
    · have : (1 : ℝ) ≤ (m : ℝ) - k + 1 := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hkm
        linarith
      have h1 : 1 ≤ Real.sqrt ((m : ℝ) - k + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ _ := Real.sqrt_le_sqrt this
      rw [div_le_one (by linarith)]; exact h1
    · have : (m : ℝ) - k + 1 ≤ 0 := by
        have : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
        linarith
      rw [Real.sqrt_eq_zero_of_nonpos this]; simp
  have hd2 : 0 < 1 + delta / 2 := by positivity
  by_cases hT : 16 / delta ^ 2 ≤ (m : ℝ) - k + 1
  · -- case A
    have hsq : 4 / delta ≤ Real.sqrt ((m : ℝ) - k + 1) := by
      apply Real.le_sqrt_of_sq_le
      calc (4 / delta) ^ 2 = 16 / delta ^ 2 := by field_simp; norm_num
        _ ≤ _ := hT
    have hinv : 1 / Real.sqrt ((m : ℝ) - k + 1) ≤ delta / 4 := by
      have hp : 0 < 4 / delta := by positivity
      have hp2 : 0 < Real.sqrt ((m : ℝ) - k + 1) := lt_of_lt_of_le hp hsq
      rw [div_le_iff₀ hp2]
      calc (1 : ℝ) = delta / 4 * (4 / delta) := by field_simp
        _ ≤ delta / 4 * Real.sqrt ((m : ℝ) - k + 1) := by
          apply mul_le_mul_of_nonneg_left hsq; positivity
    have hx : lam * s / (k : ℝ) ≤ 1 / (1 + delta / 2) := by
      rw [div_le_div_iff₀ hkpos hd2]
      nlinarith
    calc lam * s / (k : ℝ) * (1 + 1 / Real.sqrt ((m : ℝ) - k + 1))
        ≤ 1 / (1 + delta / 2) * (1 + delta / 4) := by
          apply mul_le_mul hx (by linarith) (by positivity) (by positivity)
      _ = (1 + delta / 4) / (1 + delta / 2) := by ring
      _ ≤ _ := le_max_left _ _
  · -- case B
    rw [not_le] at hT
    have hT2 : 16 / delta ^ 2 ≤ (alpha - 2) / 2 * (lam * s) := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < alpha - 2)] at hlam
      nlinarith
    have hα : 0 < (alpha + 2) / 2 := by linarith
    have hx : lam * s / (k : ℝ) ≤ 1 / ((alpha + 2) / 2) := by
      rw [div_le_div_iff₀ hkpos hα]
      nlinarith
    calc lam * s / (k : ℝ) * (1 + 1 / Real.sqrt ((m : ℝ) - k + 1))
        ≤ 1 / ((alpha + 2) / 2) * 2 := by
          apply mul_le_mul hx (by linarith) (by positivity) (by positivity)
      _ = 2 / ((alpha + 2) / 2) := by ring
      _ ≤ _ := le_max_right _ _


theorem main (s alpha : ℝ) (hs : 0 < s) (ha : 2 < alpha) (q3 : ℝ → ℝ)
    (hq3 : ∀ᶠ lam in Filter.atTop, lam * s ≤ q3 lam ∧ q3 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q3 lam) = 1)
    (delta : ℝ) (hd0 : 0 < delta) (hd1 : delta < alpha - 1) :
    Filter.Tendsto (fun lam : ℝ =>
      TeleDriving.ScarceFleet.SL (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) -
        TeleDriving.ScarceFleet.SL (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + delta) * q3 lam⌋₊)
      Filter.atTop (nhds 0) := by
  set r : ℝ := max ((1 + delta / 4) / (1 + delta / 2)) (2 / ((alpha + 2) / 2)) with hr_def
  have hr1 : r < 1 := by
    apply max_lt
    · rw [div_lt_one (by positivity)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  have hr0 : 0 ≤ r := le_trans (by positivity) (le_max_left _ _)
  let J : ℝ → ℕ := fun lam => ⌊(1 + delta / 2) * lam * s⌋₊
  let N : ℝ → ℕ := fun lam => ⌊(1 + delta) * q3 lam⌋₊
  have hlin : ∀ c : ℝ, 0 < c → Filter.Tendsto (fun lam : ℝ => lam * s * c) Filter.atTop Filter.atTop :=
    fun c hc => (Filter.tendsto_id.atTop_mul_const hs).atTop_mul_const hc
  have hN : ∀ b : ℕ, ∀ᶠ lam : ℝ in Filter.atTop,
      b + J lam ≤ N lam ∧ b + J lam ≤ mLam alpha s lam := by
    intro b
    have e1 := (hlin (delta / 2) (by positivity)).eventually_ge_atTop (b : ℝ)
    have e2 := (hlin (alpha - 1 - delta / 2) (by linarith)).eventually_ge_atTop (b : ℝ)
    filter_upwards [e1, e2, hq3, Filter.eventually_gt_atTop (0 : ℝ)] with lam h1 h2 h3 h4
    have hJ : (J lam : ℝ) ≤ (1 + delta / 2) * lam * s := Nat.floor_le (by positivity)
    constructor
    · apply Nat.le_floor
      push_cast
      have := h3.1
      nlinarith
    · apply Nat.le_floor
      push_cast
      nlinarith
  have hn : Filter.Tendsto (fun lam => N lam - J lam) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [hN b] with lam h using by omega
  have hm' : Filter.Tendsto (fun lam => mLam alpha s lam - J lam) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [hN b] with lam h using by omega
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hpn := hp.comp hn
  have hpm := hp.comp hm'
  have key : ∀ᶠ lam : ℝ in Filter.atTop,
      -(r ^ (mLam alpha s lam - J lam)) ≤ SL (muBesbes s) lam (mLam alpha s lam) (mLam alpha s lam) -
        SL (muBesbes s) lam (mLam alpha s lam) (N lam) ∧
      SL (muBesbes s) lam (mLam alpha s lam) (mLam alpha s lam) -
        SL (muBesbes s) lam (mLam alpha s lam) (N lam) ≤ r ^ (N lam - J lam) := by
    have e1 := (hlin 1 one_pos).eventually_ge_atTop (2 * (16 / delta ^ 2) / (alpha - 2))
    have e2 := (hlin (1 + delta / 2) (by positivity)).eventually_ge_atTop (1 : ℝ)
    filter_upwards [hN 0, e1, e2, Filter.eventually_gt_atTop (0 : ℝ)] with lam h0 h1 h2 h4
    have hj1 : 1 ≤ J lam := Nat.le_floor (by push_cast; nlinarith)
    have hm : alpha * lam * s - 1 ≤ (mLam alpha s lam : ℝ) := by
      have := Nat.lt_floor_add_one (alpha * lam * s)
      unfold mLam; linarith
    have hpos : ∀ k : ℕ, 1 ≤ k → 0 < rho (muBesbes s) lam (mLam alpha s lam) (k : ℝ) := by
      intro k hk
      rw [rho_formula s lam hs]
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hr : ∀ k : ℕ, J lam < k → rho (muBesbes s) lam (mLam alpha s lam) (k : ℝ) ≤ r := by
      intro k hk
      apply rho_small s alpha delta lam hs ha hd0 h4 (by linarith) _ hm k
      have := Nat.lt_floor_add_one ((1 + delta / 2) * lam * s)
      have hk' : (J lam : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have hJ : (J lam : ℝ) = ⌊(1 + delta / 2) * lam * s⌋₊ := rfl
      linarith
    have pn := pi_bound (muBesbes s) lam (mLam alpha s lam) (J lam) (N lam) r hj1 (by omega) hpos hr
    have pm := pi_bound (muBesbes s) lam (mLam alpha s lam) (J lam) (mLam alpha s lam) r hj1
      (by omega) hpos hr
    have hd : SL (muBesbes s) lam (mLam alpha s lam) (mLam alpha s lam) -
        SL (muBesbes s) lam (mLam alpha s lam) (N lam) =
        piMN (muBesbes s) lam (mLam alpha s lam) (N lam) (N lam) -
        piMN (muBesbes s) lam (mLam alpha s lam) (mLam alpha s lam) (mLam alpha s lam) := by
      unfold SL; ring
    rw [hd]
    constructor <;> linarith [pn.1, pn.2, pm.1, pm.2]
  have := tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hpm.neg) hpn
    (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)
  exact this

end TeleDriving.AsymRich

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha : 2 < alpha) (q3 : ℝ → ℝ)
    (hq3 : ∀ᶠ lam in Filter.atTop, lam * s ≤ q3 lam ∧ q3 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q3 lam) = 1)
    (delta : ℝ) (hd0 : 0 < delta) (hd1 : delta < alpha - 1) :
    Filter.Tendsto (fun lam : ℝ =>
      TeleDriving.ScarceFleet.SL (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) -
        TeleDriving.ScarceFleet.SL (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊(1 + delta) * q3 lam⌋₊)
      Filter.atTop (nhds 0) :=
  TeleDriving.AsymRich.main s alpha hs ha q3 hq3 delta hd0 hd1
