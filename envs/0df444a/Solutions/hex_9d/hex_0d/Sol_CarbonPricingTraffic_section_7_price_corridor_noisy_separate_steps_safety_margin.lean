-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_safety_margin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:57:48.999604+00:00
-- url     : https://prove2.me/submissions/39229f8d-0839-4ccf-9793-7be856d3e3bd

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_d5.hex_cb.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_eventual_neighbourhood
import Theorems.hex_20.hex_2f.Thm_CarbonPricingTraffic_lemma_4_1_emission_lipschitz_multi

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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (Bcap : J → ℝ)
    (hmargin : ∀ j, B j + Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ *
      (α * V / (1 - Real.sqrt (1 - α * κ))) < Bcap j) :
    ∀ᶠ n in Filter.atTop, ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ Bcap j := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hEN := section_7_price_corridor_noisy_separate_steps_eventual_neighbourhood N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC
    lam h0 obs hstep V hV
  set Cw := ∑ i, w i * ∑ ip, g i ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
    (Finset.sum_nonneg fun ip _ => sq_nonneg _)
  set s : ℕ → ℝ := fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  have hS0 : ∀ n, 0 ≤ ∑ j, (lam n j - ls j) ^ 2 / w j :=
    fun n => Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  -- weighted emission Lipschitz bound
  have hpt : ∀ n j, μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - Inst.totalExt (Inst.constExt g) j xstar) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt Cw * s n := by
    intro n j
    have hL := lemma_4_1_emission_lipschitz_multi N τ μ hμ hsm g ls (lam n) xstar (xs (lam n))
      hxstar (hxs (lam n) (hnn n)) j
    have hcs : ∀ ip, (∑ k, (lam n k - ls k) * g k ip) ^ 2 ≤
        (∑ k, (lam n k - ls k) ^ 2 / w k) * (∑ k, w k * g k ip ^ 2) := by
      intro ip
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => (lam n k - ls k) / Real.sqrt (w k)) (fun k => Real.sqrt (w k) * g k ip)
      have e1 : ∀ k, (lam n k - ls k) / Real.sqrt (w k) * (Real.sqrt (w k) * g k ip) =
          (lam n k - ls k) * g k ip := fun k => by
        have := Real.sqrt_pos.mpr (hw k)
        field_simp
      have e2 : ∀ k, ((lam n k - ls k) / Real.sqrt (w k)) ^ 2 = (lam n k - ls k) ^ 2 / w k :=
        fun k => by rw [div_pow, Real.sq_sqrt (hw k).le]
      have e3 : ∀ k, (Real.sqrt (w k) * g k ip) ^ 2 = w k * g k ip ^ 2 :=
        fun k => by rw [mul_pow, Real.sq_sqrt (hw k).le]
      simp only [e1, e2, e3] at h
      exact h
    have hsumip : ∑ ip, (∑ k, (lam n k - ls k) * g k ip) ^ 2 ≤
        (∑ k, (lam n k - ls k) ^ 2 / w k) * Cw := by
      calc ∑ ip, (∑ k, (lam n k - ls k) * g k ip) ^ 2
          ≤ ∑ ip, (∑ k, (lam n k - ls k) ^ 2 / w k) * (∑ k, w k * g k ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => hcs ip
        _ = (∑ k, (lam n k - ls k) ^ 2 / w k) * Cw := by
            rw [← Finset.mul_sum, hCw, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    have hgj : 0 ≤ ∑ ip, g j ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
    have h2 : (μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - Inst.totalExt (Inst.constExt g) j xstar)) ^ 2 ≤
        (∑ ip, g j ip ^ 2) * Cw * (∑ k, (lam n k - ls k) ^ 2 / w k) := by
      rw [mul_pow]
      calc μ ^ 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - Inst.totalExt (Inst.constExt g) j xstar) ^ 2
          ≤ (∑ ip, g j ip ^ 2) * ∑ ip, (∑ k, (lam n k - ls k) * g k ip) ^ 2 := hL
        _ ≤ (∑ ip, g j ip ^ 2) * ((∑ k, (lam n k - ls k) ^ 2 / w k) * Cw) :=
            mul_le_mul_of_nonneg_left hsumip hgj
        _ = (∑ ip, g j ip ^ 2) * Cw * (∑ k, (lam n k - ls k) ^ 2 / w k) := by ring
    have h3 := (le_abs_self _).trans (Real.abs_le_sqrt h2)
    rw [Real.sqrt_mul (mul_nonneg hgj hCw0), Real.sqrt_mul hgj] at h3
    exact h3
  rw [Filter.eventually_all]
  intro j
  set L := Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt Cw / μ with hLdef
  set R := α * V / (1 - Real.sqrt (1 - α * κ)) with hR
  have hL0 : 0 ≤ L := by positivity
  have hm : 0 < Bcap j - B j - L * R := by
    have := hmargin j
    linarith
  set m := Bcap j - B j - L * R with hmdef
  have hε : 0 < m / (L + 1) := by positivity
  obtain ⟨N0, hN0⟩ := hEN (m / (L + 1)) hε
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun n hn hj => ?_⟩
  have h1 := hN0 n hn
  have h2 := hpt n j
  have h3 : Inst.totalExt (Inst.constExt g) j (xs (lam n)) - Inst.totalExt (Inst.constExt g) j xstar ≤ L * s n := by
    rw [hLdef, div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  have h4 : L * s n ≤ L * (R + m / (L + 1)) := mul_le_mul_of_nonneg_left h1 hL0
  have h5 : L * (m / (L + 1)) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have h6 := hdown j hj
  nlinarith
