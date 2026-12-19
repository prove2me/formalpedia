-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_budget_deviation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:11:04.010419+00:00
-- url     : https://prove2.me/submissions/bbd4784b-d672-4f75-8899-aa7118b0ce03

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_bf.hex_3f.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_flow_bound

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
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    (∀ n j, ls j < hi j → μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ)))) ∧
    (∀ n j, lo j < ls j → μ * (B j - Inst.totalExt (Inst.constExt g) j (xs (lam n))) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ)))) := by
  have key : ∀ n j, μ * |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar| ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ))) := by
    intro n j
    have hflow := section_7_price_corridor_noisy_separate_steps_flow_bound N τ μ hμ hsm g B w hw xs hxs ls
      xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lam h0 obs hstep V hV n
    set R := Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
      α * V / (1 - Real.sqrt (1 - α * κ)) with hR
    set e := Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) with he
    have hd : Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
        Inst.totalExt (Inst.constExt g) j xstar = ∑ ip, g j ip * (xs (lam n) ip - xstar ip) := by
      simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
    have hcs1 : |∑ ip, g j ip * (xs (lam n) ip - xstar ip)| ≤ Real.sqrt (∑ ip, g j ip ^ 2) * e :=
      by
        refine abs_le.mpr ⟨?_, Real.sum_mul_le_sqrt_mul_sqrt _ _ _⟩
        have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun ip => -g j ip)
          (fun ip => xs (lam n) ip - xstar ip)
        simp only [neg_sq, neg_mul, Finset.sum_neg_distrib] at h
        linarith
    rw [hd]
    have h2 : μ * |∑ ip, g j ip * (xs (lam n) ip - xstar ip)| ≤
        μ * (Real.sqrt (∑ ip, g j ip ^ 2) * e) := mul_le_mul_of_nonneg_left hcs1 hμ.le
    have h3 : Real.sqrt (∑ ip, g j ip ^ 2) * (μ * e) ≤
        Real.sqrt (∑ ip, g j ip ^ 2) * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * R) :=
      mul_le_mul_of_nonneg_left hflow (Real.sqrt_nonneg _)
    have q1 : μ * (Real.sqrt (∑ ip, g j ip ^ 2) * e) =
        Real.sqrt (∑ ip, g j ip ^ 2) * (μ * e) := by ring
    have q2 : Real.sqrt (∑ ip, g j ip ^ 2) * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * R) =
        Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * R := by ring
    linarith
  refine ⟨fun n j hj => ?_, fun n j hj => ?_⟩
  · have hk := key n j
    have hd := hdown j hj
    have ha := le_abs_self (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar)
    have : μ * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j) ≤
        μ * |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
          Inst.totalExt (Inst.constExt g) j xstar| :=
      mul_le_mul_of_nonneg_left (by linarith) hμ.le
    linarith
  · have hk := key n j
    have hu := hup j hj
    have ha := neg_abs_le (Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
      Inst.totalExt (Inst.constExt g) j xstar)
    have : μ * (B j - Inst.totalExt (Inst.constExt g) j (xs (lam n))) ≤
        μ * |Inst.totalExt (Inst.constExt g) j (xs (lam n)) -
          Inst.totalExt (Inst.constExt g) j xstar| :=
      mul_le_mul_of_nonneg_left (by linarith) hμ.le
    linarith
