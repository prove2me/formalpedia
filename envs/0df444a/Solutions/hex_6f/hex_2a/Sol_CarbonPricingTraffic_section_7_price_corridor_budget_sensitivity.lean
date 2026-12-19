-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_budget_sensitivity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:49:27.585469+00:00
-- url     : https://prove2.me/submissions/5527cbe3-8bd2-446f-8426-eb035b7e9579

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (lo hi B₁ B₂ : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo j ≤ l₁ j ∧ l₁ j ≤ hi j) (h₂ : ∀ j, lo j ≤ l₂ j ∧ l₂ j ≤ hi j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo j < l₁ j → B₁ j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B₁ j)
    (hup₂ : ∀ j, lo j < l₂ j → B₂ j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B₂ j) :
    μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ j, (l₁ j - l₂ j) * (B₂ j - B₁ j) ∧
      μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ j, (hi j - lo j) * |B₂ j - B₁ j| := by
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hterm : ∀ j, (l₂ j - l₁ j) * (B₂ j - B₁ j) ≤ (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) := by
    intro j
    rcases lt_trichotomy (l₁ j) (l₂ j) with hlt | heq | hgt
    · have a := hup₂ j (lt_of_le_of_lt (h₁ j).1 hlt)
      have b := hdown₁ j (lt_of_lt_of_le hlt (h₂ j).2)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simp only [hGt]; linarith
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have a := hup₁ j (lt_of_le_of_lt (h₂ j).1 hgt)
      have b := hdown₂ j (lt_of_lt_of_le hgt (h₁ j).2)
      apply mul_le_mul_of_nonpos_left _ (by linarith)
      simp only [hGt]; linarith
  have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l₁ l₂ x₁ x₂ hx₁ hx₂).1
  have h' : μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ -∑ j, (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) := h
  have hsum : ∑ j, (l₂ j - l₁ j) * (B₂ j - B₁ j) ≤ ∑ j, (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) :=
    Finset.sum_le_sum fun j _ => hterm j
  have part1 : μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ j, (l₁ j - l₂ j) * (B₂ j - B₁ j) := by
    have : ∑ j, (l₁ j - l₂ j) * (B₂ j - B₁ j) = -∑ j, (l₂ j - l₁ j) * (B₂ j - B₁ j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  refine ⟨part1, part1.trans (Finset.sum_le_sum fun j _ => ?_)⟩
  have hw : |l₁ j - l₂ j| ≤ hi j - lo j := by
    rw [abs_le]
    constructor <;> linarith [(h₁ j).1, (h₁ j).2, (h₂ j).1, (h₂ j).2]
  calc (l₁ j - l₂ j) * (B₂ j - B₁ j) ≤ |(l₁ j - l₂ j) * (B₂ j - B₁ j)| := le_abs_self _
    _ = |l₁ j - l₂ j| * |B₂ j - B₁ j| := abs_mul _ _
    _ ≤ (hi j - lo j) * |B₂ j - B₁ j| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
