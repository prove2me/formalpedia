-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_emission_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:04:08.221337+00:00
-- url     : https://prove2.me/submissions/a2e43ac2-bf53-4f2d-b5a9-3cb12c3bc43d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_9f.hex_8a.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_linear_rate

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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n j, μ ^ 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
        Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * (∑ j, w j * ∑ ip, g j ip ^ 2) *
        ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by
  intro n j
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  have hrate := section_7_price_corridor_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs hxs ls
    xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 hstep n
  set C := ∑ j, w j * ∑ ip, g j ip ^ 2 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set E := ∑ ip, (xs (lam n) ip - xstar ip) ^ 2 with hE
  set Dn := ∑ j, (lam n j - ls j) ^ 2 / w j with hDn
  have hgj0 : 0 ≤ ∑ ip, g j ip ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- emission deviation by Cauchy–Schwarz
  have hd : Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar = ∑ ip, g j ip * (xs (lam n) ip - xstar ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hG : (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤ (∑ ip, g j ip ^ 2) * E := by
    rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- flow error by Lemma 4.1
  have hEb : μ ^ 2 * E ≤ Dn * C := by
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam n) xstar (xs (lam n))
      hxstar (hxs _ (hnn n))).2
    have hpt : ∀ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤
        (∑ j, (lam n j - ls j) ^ 2 / w j) * ∑ j, w j * g j ip ^ 2 := by
      intro ip
      have e : ∑ j, (lam n j - ls j) * g j ip =
          ∑ j, ((lam n j - ls j) / Real.sqrt (w j)) * (Real.sqrt (w j) * g j ip) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
        field_simp
      have e1 : ∀ j, ((lam n j - ls j) / Real.sqrt (w j)) ^ 2 = (lam n j - ls j) ^ 2 / w j :=
        fun j => by rw [div_pow, Real.sq_sqrt (hw j).le]
      have e2 : ∀ j, (Real.sqrt (w j) * g j ip) ^ 2 = w j * g j ip ^ 2 := fun j => by
        rw [mul_pow, Real.sq_sqrt (hw j).le]
      rw [e]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => (lam n j - ls j) / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * g j ip)
      simp only [e1, e2] at this
      exact this
    have hcs2 : ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤
        (∑ j, (lam n j - ls j) ^ 2 / w j) * C := by
      calc ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2
          ≤ ∑ ip, ((∑ j, (lam n j - ls j) ^ 2 / w j) * ∑ j, w j * g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => hpt ip
        _ = (∑ j, (lam n j - ls j) ^ 2 / w j) * ∑ ip, ∑ j, w j * g j ip ^ 2 := by
            rw [Finset.mul_sum]
        _ = (∑ j, (lam n j - ls j) ^ 2 / w j) * C := by
            rw [hC, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    change μ ^ 2 * E ≤ _ at h
    linarith
  have h1 : μ ^ 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤ (∑ ip, g j ip ^ 2) * (μ ^ 2 * E) := by
    have := mul_le_mul_of_nonneg_left hG (sq_nonneg μ)
    linarith [this, show μ ^ 2 * ((∑ ip, g j ip ^ 2) * E) = (∑ ip, g j ip ^ 2) * (μ ^ 2 * E) by ring]
  have h2 : (∑ ip, g j ip ^ 2) * (μ ^ 2 * E) ≤ (∑ ip, g j ip ^ 2) * (Dn * C) :=
    mul_le_mul_of_nonneg_left hEb hgj0
  have h3 : (∑ ip, g j ip ^ 2) * (Dn * C) ≤
      (∑ ip, g j ip ^ 2) * (((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) * C) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrate hC0) hgj0
  have e : (∑ ip, g j ip ^ 2) * (((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) * C) =
      (∑ ip, g j ip ^ 2) * C * ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by ring
  linarith
