-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_bounds_sensitivity_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:01:26.036207+00:00
-- url     : https://prove2.me/submissions/6fb9483c-e825-427d-9556-37e950024382

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo₁ hi₁ lo₂ hi₂ : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo₁ j ≤ l₁ j ∧ l₁ j ≤ hi₁ j) (h₂ : ∀ j, lo₂ j ≤ l₂ j ∧ l₂ j ≤ hi₂ j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo₁ j < l₁ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi₁ j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j)
    (hup₂ : ∀ j, lo₂ j < l₂ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi₂ j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B j) :
    μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤
      ∑ j, max |lo₂ j - lo₁ j| |hi₂ j - hi₁ j| *
        |Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁| := by
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  -- per-pollutant bound: -(l₂-l₁)(G₂-G₁) ≤ δ_j |G₂-G₁|
  have hterm : ∀ j, -((l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁)) ≤
      max |lo₂ j - lo₁ j| |hi₂ j - hi₁ j| * |Gt j x₂ - Gt j x₁| := by
    intro j
    have hδ0 : 0 ≤ max |lo₂ j - lo₁ j| |hi₂ j - hi₁ j| := le_max_of_le_left (abs_nonneg _)
    have hA : 0 ≤ |Gt j x₂ - Gt j x₁| := abs_nonneg _
    -- generic: if |l₂-l₁| ≤ δ then -(Δl ΔG) ≤ δ |ΔG|
    have generic : |l₂ j - l₁ j| ≤ max |lo₂ j - lo₁ j| |hi₂ j - hi₁ j| →
        -((l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁)) ≤
          max |lo₂ j - lo₁ j| |hi₂ j - hi₁ j| * |Gt j x₂ - Gt j x₁| := by
      intro hl
      calc -((l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁))
          ≤ |(l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁)| := neg_le_abs _
        _ = |l₂ j - l₁ j| * |Gt j x₂ - Gt j x₁| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hl hA
    rcases lt_trichotomy (l₁ j) (l₂ j) with hlt | heq | hgt
    · -- l₂ > l₁
      by_cases hc : lo₂ j < l₂ j ∧ l₁ j < hi₁ j
      · have a := hup₂ j hc.1
        have b := hdown₁ j hc.2
        have : 0 ≤ (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) :=
          mul_nonneg (by linarith) (by simp only [hGt]; linarith)
        linarith [mul_nonneg hδ0 hA]
      · apply generic
        rw [abs_of_pos (by linarith)]
        rcases not_and_or.mp hc with h | h
        · have : l₂ j = lo₂ j := le_antisymm (not_lt.mp h) (h₂ j).1
          refine le_max_of_le_left ((le_abs_self _).trans' ?_)
          linarith [(h₁ j).1]
        · have : l₁ j = hi₁ j := le_antisymm (h₁ j).2 (not_lt.mp h)
          refine le_max_of_le_right ((le_abs_self _).trans' ?_)
          linarith [(h₂ j).2]
    · rw [heq, sub_self, zero_mul, neg_zero]; exact mul_nonneg hδ0 hA
    · -- l₁ > l₂
      by_cases hc : lo₁ j < l₁ j ∧ l₂ j < hi₂ j
      · have a := hup₁ j hc.1
        have b := hdown₂ j hc.2
        have : 0 ≤ (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by simp only [hGt]; linarith)
        linarith [mul_nonneg hδ0 hA]
      · apply generic
        rw [abs_of_neg (by linarith)]
        rcases not_and_or.mp hc with h | h
        · have : l₁ j = lo₁ j := le_antisymm (not_lt.mp h) (h₁ j).1
          refine le_max_of_le_left ?_
          rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith [(h₂ j).1])
        · have : l₂ j = hi₂ j := le_antisymm (h₂ j).2 (not_lt.mp h)
          refine le_max_of_le_right ?_
          rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith [(h₁ j).2])
  have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l₁ l₂ x₁ x₂ hx₁ hx₂).1
  have h' : μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ -∑ j, (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) := h
  rw [← Finset.sum_neg_distrib] at h'
  exact h'.trans (Finset.sum_le_sum fun j _ => hterm j)
