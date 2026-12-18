-- Prove2me | solution 1 for SFTvsICL.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:55:18.764138+00:00
-- url     : https://prove2.me/submissions/3e30f820-bc03-414a-bd16-499c33613771

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The errors (4.1) are never `⊥`: they are `⊤` or a real number. -/
lemma err41_cases (α : ℝ) (t : UserType) (a : Alg) (N : ℝ≥0) :
    err41 α t a N = ⊤ ∨ ∃ e : ℝ, err41 α t a N = (e : EReal) := by
  cases a with
  | ICL => exact Or.inr ⟨_, rfl⟩
  | SFT =>
    simp only [err41]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

/-- Revealed preference: a best response at the lower per-unit cost `H₁ = p₁ + h(R₁)` demands at
least as much compute as a best response at the higher cost `H₂ = p₂ + h(R₂)`. -/
lemma demand_anti (α : ℝ) (T : Measure UserType) (RI RS p₁ p₂ : ℝ) (h : ℝ≥0 → ℝ)
    (menu : Set Alg) (hmenu : Alg.ICL ∈ menu) (R₁ R₂ : ℝ≥0) (hH : p₁ + h R₁ < p₂ + h R₂)
    (t : UserType) (x y : Action) (hx : x ∈ (game41 α T RI RS p₁ h menu).BR t R₁)
    (hy : y ∈ (game41 α T RI RS p₂ h menu).BR t R₂) :
    rates RI RS y.1 * (y.2 : ℝ) ≤ rates RI RS x.1 * (x.2 : ℝ) := by
  obtain ⟨hxm, hx⟩ := hx
  obtain ⟨hym, hy⟩ := hy
  have h1 := hx y hym
  have h2 := hy x hxm
  have h3 := hx (Alg.ICL, 0) hmenu
  have h4 := hy (Alg.ICL, 0) hmenu
  simp only [LSCG.cost, game41] at h1 h2 h3 h4
  -- both errors are finite
  have fin : ∀ z : Action, ∀ q : ℝ, err41 α t z.1 z.2 + (q : EReal) ≤
      err41 α t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * (p₁ + h R₁)) : ℝ) : EReal) ∨
      err41 α t z.1 z.2 + (q : EReal) ≤
      err41 α t Alg.ICL 0 + (((rates RI RS Alg.ICL * ((0 : ℝ≥0) : ℝ) * (p₂ + h R₂)) : ℝ) : EReal) →
      ∃ e : ℝ, err41 α t z.1 z.2 = (e : EReal) := by
    intro z q hz
    rcases err41_cases α t z.1 z.2 with he | he
    · exfalso
      rw [he, EReal.top_add_coe] at hz
      simp only [err41, NNReal.coe_zero, mul_zero, zero_mul] at hz
      rcases hz with hz | hz <;>
      · rw [top_le_iff, ← EReal.coe_add] at hz
        exact EReal.coe_ne_top _ hz
    · exact he
  obtain ⟨ex, hex⟩ := fin x _ (Or.inl h3)
  obtain ⟨ey, hey⟩ := fin y _ (Or.inr h4)
  rw [hex, hey, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  nlinarith

/-- Aggregation: if `H₁ < H₂`, the congestion of an equilibrium at `H₂` is at most the congestion
of an equilibrium at `H₁`. -/
lemma cong_anti (α : ℝ) (T : Measure UserType) (RI RS p₁ p₂ : ℝ) (h : ℝ≥0 → ℝ)
    (menu : Set Alg) (hmenu : Alg.ICL ∈ menu) (R₁ R₂ : ℝ≥0) (hH : p₁ + h R₁ < p₂ + h R₂)
    (π₁ π₂ : Kernel UserType Action)
    (h₁ : (game41 α T RI RS p₁ h menu).IsEquilibrium π₁ R₁)
    (h₂ : (game41 α T RI RS p₂ h menu).IsEquilibrium π₂ R₂) : R₂ ≤ R₁ := by
  obtain ⟨hk₁, hb₁, hc₁⟩ := h₁
  obtain ⟨hk₂, hb₂, hc₂⟩ := h₂
  have key : ∀ᵐ t ∂T, ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₂ t) ≤
      ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₁ t) := by
    simp only [game41] at hb₁ hb₂
    filter_upwards [hb₁, hb₂] with t ht₁ ht₂
    set c : ℝ≥0∞ := ⨅ x ∈ (game41 α T RI RS p₁ h menu).BR t R₁,
      ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) with hc
    calc ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₂ t)
        ≤ ∫⁻ _x, c ∂(π₂ t) := by
          apply lintegral_mono_ae
          filter_upwards [ht₂] with y hy
          apply le_iInf₂
          intro x hx
          exact ENNReal.ofReal_le_ofReal (demand_anti α T RI RS p₁ p₂ h menu hmenu R₁ R₂ hH t x y
            hx hy)
      _ = c := by simp
      _ = ∫⁻ _x, c ∂(π₁ t) := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (rates RI RS x.1 * (x.2 : ℝ)) ∂(π₁ t) := by
          apply lintegral_mono_ae
          filter_upwards [ht₁] with x hx
          exact iInf₂_le x hx
  have : (game41 α T RI RS p₂ h menu).congestion π₂ ≤
      (game41 α T RI RS p₁ h menu).congestion π₁ := by
    simp only [LSCG.congestion, game41]
    exact lintegral_mono_ae key
  rw [hc₁, hc₂] at this
  exact_mod_cast this

end SFTvsICL

open SFTvsICL MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) (p₁ p₂ : ℝ) (hp₁ : 0 < p₁) (hp : p₁ < p₂)
    (π₁ π₂ : Kernel UserType Action) (R₁ R₂ : ℝ≥0)
    (h₁ : (game41 α T RI RS p₁ h Set.univ).IsEquilibrium π₁ R₁)
    (h₂ : (game41 α T RI RS p₂ h Set.univ).IsEquilibrium π₂ R₂) :
    R₂ ≤ R₁ := by
  by_contra hlt
  push_neg at hlt
  have hH : p₁ + h R₁ < p₂ + h R₂ := by
    have := hh.2.1 hlt
    linarith
  exact absurd (cong_anti α T RI RS p₁ p₂ h Set.univ (Set.mem_univ _) R₁ R₂ hH π₁ π₂ h₁ h₂)
    (not_le.mpr hlt)

