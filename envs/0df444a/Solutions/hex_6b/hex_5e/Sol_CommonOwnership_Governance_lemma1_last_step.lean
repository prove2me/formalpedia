-- Prove2me | solution 1 for CommonOwnership.Governance.lemma1_last_step
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:49.973992+00:00
-- url     : https://prove2.me/submissions/9c4fd2e2-5a2e-40c8-9d7b-3649a3597623

import Mathlib
import Definitions.hex_12.hex_9b.Def_CommonOwnership_Governance_Model

open CommonOwnership.Governance

theorem solution (θ β : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (P P' : ℝ → ℝ) (hPd : ∀ l ∈ Set.Icc (0:ℝ) 1, HasDerivAt P (P' l) l)
    (hP'nn : ∀ l ∈ Set.Icc (0:ℝ) 1, 0 ≤ P' l) (hP'pos : ∀ l ∈ Set.Ico (0:ℝ) 1, 0 < P' l) :
    ∀ s ∈ Set.Icc (0:ℝ) β, ∃ d : ℝ,
      HasDerivAt (fun x => P (lam θ β x)) d s ∧ 0 ≤ d ∧ (d = 0 ↔ s = 0 ∨ s = β) := by
  intro s hs
  have hD : 0 < (β - s) ^ 2 + θ * s ^ 2 := by
    rcases hs.1.eq_or_lt with h | h
    · subst s
      simpa using pow_pos hβ 2
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hθ (pow_pos h 2))
  have hmem : lam θ β s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hθ.le (sq_nonneg s)) hD.le,
      (div_le_one₀ hD).2 (le_add_of_nonneg_left (sq_nonneg _))⟩
  have hlam : HasDerivAt (lam θ β)
      (2 * θ * β * s * (β - s) / ((β - s) ^ 2 + θ * s ^ 2) ^ 2) s := by
    have hn : HasDerivAt (fun x : ℝ => θ * x ^ 2) (θ * (2 * s)) s := by
      simpa using ((hasDerivAt_id' s).pow 2).const_mul θ
    have hb : HasDerivAt (fun x : ℝ => (β - x) ^ 2) (2 * (β - s) * (-1)) s := by
      simpa using! ((hasDerivAt_id' s).const_sub β).pow 2
    rw [show 2 * θ * β * s * (β - s) =
      θ * (2 * s) * ((β - s) ^ 2 + θ * s ^ 2) -
      θ * s ^ 2 * (2 * (β - s) * (-1) + θ * (2 * s)) by ring]
    exact hn.div (hb.add hn) hD.ne'
  refine ⟨_, (hPd _ hmem).comp s hlam, ?_, ?_⟩
  · have hs0 := hs.1
    have hbs := sub_nonneg.mpr hs.2
    exact mul_nonneg (hP'nn _ hmem) (by positivity)
  constructor
  · intro hz
    by_contra! h
    have hs0 := lt_of_le_of_ne hs.1 h.1.symm
    have hbs := sub_pos.mpr (lt_of_le_of_ne hs.2 h.2)
    have hlt : lam θ β s < 1 :=
      (div_lt_one₀ hD).2 (lt_add_of_pos_left _ (pow_pos hbs 2))
    exact (mul_pos (hP'pos _ ⟨hmem.1, hlt⟩) (by positivity)).ne' hz
  · rintro (rfl | rfl) <;> simp
