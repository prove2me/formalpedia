-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_equilibrium_flow_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:00:37.091115+00:00
-- url     : https://prove2.me/submissions/9e4596ad-8d1d-4593-85cf-64566fc29a40

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo j ≤ l₁ j ∧ l₁ j ≤ hi j) (h₂ : ∀ j, lo j ≤ l₂ j ∧ l₂ j ≤ hi j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo j < l₁ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j)
    (hup₂ : ∀ j, lo j < l₂ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B j) :
    x₁ = x₂ ∧ ∀ j, Inst.totalExt (Inst.constExt g) j x₁ = Inst.totalExt (Inst.constExt g) j x₂ := by
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hterm : ∀ j, 0 ≤ (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) := by
    intro j
    rcases lt_trichotomy (l₁ j) (l₂ j) with hlt | heq | hgt
    · have a := hup₂ j (lt_of_le_of_lt (h₁ j).1 hlt)
      have b := hdown₁ j (lt_of_lt_of_le hlt (h₂ j).2)
      exact mul_nonneg (by linarith) (by simp only [hGt]; linarith)
    · rw [heq, sub_self, zero_mul]
    · have a := hup₁ j (lt_of_le_of_lt (h₂ j).1 hgt)
      have b := hdown₂ j (lt_of_lt_of_le hgt (h₁ j).2)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by simp only [hGt]; linarith)
  have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l₁ l₂ x₁ x₂ hx₁ hx₂).1
  have hsum : 0 ≤ ∑ j, (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) :=
    Finset.sum_nonneg fun j _ => hterm j
  have hE : ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ 0 := by
    have : μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ 0 := by
      have h' : μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ -∑ j, (l₂ j - l₁ j) * (Gt j x₂ - Gt j x₁) := h
      linarith
    by_contra hc
    push Not at hc
    have := mul_pos hμ hc
    linarith
  have hx : x₁ = x₂ := by
    funext ip
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ip _ => sq_nonneg (x₂ ip - x₁ ip))).mp
      (le_antisymm hE (Finset.sum_nonneg fun ip _ => sq_nonneg _)) ip (Finset.mem_univ ip)
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h0
    linarith
  exact ⟨hx, fun j => by rw [hx]⟩
