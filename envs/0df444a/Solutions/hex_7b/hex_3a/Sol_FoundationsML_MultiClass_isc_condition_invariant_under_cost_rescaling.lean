-- Prove2me | solution 1 for FoundationsML.MultiClass.isc_condition_invariant_under_cost_rescaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:33:49.022159+00:00
-- url     : https://prove2.me/submissions/25373eed-9c6d-4a4f-832c-1ec51ef2094a

import Mathlib

open Finset

theorem solution {K : ℕ} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ))
    (a' a'' : Fin K → ℝ) (ha' : ∀ c, 0 < a' c) (ha'' : ∀ c, 0 < a'' c)
    (hISC : ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a' c * q c < a' k * q k) →
      sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) <
        sInf ((fun f => ∑ k, q k * Ψ k f) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c})) :
    ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a'' c * q c < a'' k * q k) →
      sInf ((fun f => ∑ k, q k * (Ψ k f * a'' k / a' k)) '' Ω) <
        sInf ((fun f => ∑ k, q k * (Ψ k f * a'' k / a' k)) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c}) := by
  intro q hq0 _ c ⟨k, hk⟩
  set q' : Fin K → ℝ := fun l => q l * a'' l / a' l
  set Z := ∑ l, q' l
  have hq'0 : ∀ l, 0 ≤ q' l := fun l => div_nonneg (mul_nonneg (hq0 l) (ha'' l).le) (ha' l).le
  have hqk : 0 < q k := by
    by_contra h; push Not at h
    have : q k = 0 := le_antisymm h (hq0 k)
    rw [this, mul_zero] at hk
    linarith [mul_nonneg (ha'' c).le (hq0 c)]
  have hZ : 0 < Z := by
    have hpos : 0 < q' k := div_pos (mul_pos hqk (ha'' k)) (ha' k)
    exact lt_of_lt_of_le hpos (single_le_sum (fun l _ => hq'0 l) (mem_univ k))
  set p : Fin K → ℝ := fun l => q' l / Z
  have hp0 : ∀ l, 0 ≤ p l := fun l => div_nonneg (hq'0 l) hZ.le
  have hp1 : ∑ l, p l = 1 := by simp only [p]; rw [← sum_div, div_self hZ.ne']
  have hpc : a' c * p c < a' k * p k := by
    simp only [p, q']
    have e : ∀ l, a' l * (q l * a'' l / a' l / Z) = a'' l * q l / Z := by
      intro l; field_simp [(ha' l).ne']
    rw [e, e]
    exact div_lt_div_of_pos_right hk hZ
  have h := hISC p hp0 hp1 c ⟨k, hpc⟩
  -- the rescaled risk is Z times the p-risk
  have hfun : (fun f => ∑ l, q l * (Ψ l f * a'' l / a' l)) =
      (fun x => Z • x) ∘ (fun f => ∑ l, p l * Ψ l f) := by
    funext f
    simp only [Function.comp, smul_eq_mul, p, q', mul_sum]
    refine sum_congr rfl fun l _ => ?_
    field_simp [hZ.ne', (ha' l).ne']
  rw [hfun, Set.image_comp, Set.image_comp, Set.image_smul, Set.image_smul,
    Real.sInf_smul_of_nonneg hZ.le, Real.sInf_smul_of_nonneg hZ.le, smul_eq_mul, smul_eq_mul]
  exact mul_lt_mul_of_pos_left h hZ
