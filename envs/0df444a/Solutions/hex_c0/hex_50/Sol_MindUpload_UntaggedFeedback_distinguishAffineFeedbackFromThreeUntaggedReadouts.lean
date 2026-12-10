-- Prove2me | solution 1 for MindUpload.UntaggedFeedback.distinguishAffineFeedbackFromThreeUntaggedReadouts
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T17:34:01.502086+00:00
-- url     : https://prove2.me/submissions/b593e607-f2c8-413d-b083-b56486fe1d78

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace UntaggedFeedbackAuxUf2

def sameReadoutsAuxUf2 (p q r P Q R : ℝ) : Prop :=
  ∀ v : ℝ, (v = p ∨ v = q ∨ v = r) ↔ (v = P ∨ v = Q ∨ v = R)

end UntaggedFeedbackAuxUf2

theorem solution
    (x y z a b u v : ℝ) (hxy : x < y) (hyz : y < z) (ha : a ≠ 0) (hu : u ≠ 0) :
    UntaggedFeedbackAuxUf2.sameReadoutsAuxUf2 (a * x + b) (a * y + b) (a * z + b)
        (u * x + v) (u * y + v) (u * z + v) ↔
    (a = u ∧ b = v) ∨ (x + z = 2 * y ∧ u = -a ∧ v = b + a * (x + z)) := by
  constructor
  · intro h
    have hmem : ∀ w : ℝ, (w = a * x + b ∨ w = a * y + b ∨ w = a * z + b) ↔
        (w = u * x + v ∨ w = u * y + v ∨ w = u * z + v) := h
    -- Membership of each readout in the other triple.
    have hAxU := (hmem (a * x + b)).mp (Or.inl rfl)
    have hAyU := (hmem (a * y + b)).mp (Or.inr (Or.inl rfl))
    have hAzU := (hmem (a * z + b)).mp (Or.inr (Or.inr rfl))
    have hUxA := (hmem (u * x + v)).mpr (Or.inl rfl)
    have hUyA := (hmem (u * y + v)).mpr (Or.inr (Or.inl rfl))
    have hUzA := (hmem (u * z + v)).mpr (Or.inr (Or.inr rfl))
    -- The permutation forced by the signs: identity if signs agree,
    -- reversal if they differ. Extremal values coincide as set elements.
    have hcorr : (a * x + b = u * x + v ∧ a * y + b = u * y + v ∧ a * z + b = u * z + v) ∨
        (a * x + b = u * z + v ∧ a * y + b = u * y + v ∧ a * z + b = u * x + v) := by
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
        rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
      · left
        have hAxy : a * y + b < a * x + b := by
          have hh := mul_lt_mul_of_neg_left hxy ha_neg; linarith
        have hAyz : a * z + b < a * y + b := by
          have hh := mul_lt_mul_of_neg_left hyz ha_neg; linarith
        have hUxy : u * y + v < u * x + v := by
          have hh := mul_lt_mul_of_neg_left hxy hu_neg; linarith
        have hUyz : u * z + v < u * y + v := by
          have hh := mul_lt_mul_of_neg_left hyz hu_neg; linarith
        have he1 : a * x + b = u * x + v := by
          rcases hAxU with hh | hh | hh <;> rcases hUxA with hh' | hh' | hh' <;> linarith
        have he3 : a * z + b = u * z + v := by
          rcases hAzU with hh | hh | hh <;> rcases hUzA with hh' | hh' | hh' <;> linarith
        have he2 : a * y + b = u * y + v := by
          rcases hAyU with hh | hh | hh <;> linarith
        exact ⟨he1, he2, he3⟩
      · right
        have hAxy : a * y + b < a * x + b := by
          have hh := mul_lt_mul_of_neg_left hxy ha_neg; linarith
        have hAyz : a * z + b < a * y + b := by
          have hh := mul_lt_mul_of_neg_left hyz ha_neg; linarith
        have hUxy : u * x + v < u * y + v := by
          have hh := mul_lt_mul_of_pos_left hxy hu_pos; linarith
        have hUyz : u * y + v < u * z + v := by
          have hh := mul_lt_mul_of_pos_left hyz hu_pos; linarith
        have he1 : a * x + b = u * z + v := by
          rcases hAxU with hh | hh | hh <;> rcases hUzA with hh' | hh' | hh' <;> linarith
        have he3 : a * z + b = u * x + v := by
          rcases hAzU with hh | hh | hh <;> rcases hUxA with hh' | hh' | hh' <;> linarith
        have he2 : a * y + b = u * y + v := by
          rcases hAyU with hh | hh | hh <;> linarith
        exact ⟨he1, he2, he3⟩
      · right
        have hAxy : a * x + b < a * y + b := by
          have hh := mul_lt_mul_of_pos_left hxy ha_pos; linarith
        have hAyz : a * y + b < a * z + b := by
          have hh := mul_lt_mul_of_pos_left hyz ha_pos; linarith
        have hUxy : u * y + v < u * x + v := by
          have hh := mul_lt_mul_of_neg_left hxy hu_neg; linarith
        have hUyz : u * z + v < u * y + v := by
          have hh := mul_lt_mul_of_neg_left hyz hu_neg; linarith
        have he1 : a * x + b = u * z + v := by
          rcases hAxU with hh | hh | hh <;> rcases hUzA with hh' | hh' | hh' <;> linarith
        have he3 : a * z + b = u * x + v := by
          rcases hAzU with hh | hh | hh <;> rcases hUxA with hh' | hh' | hh' <;> linarith
        have he2 : a * y + b = u * y + v := by
          rcases hAyU with hh | hh | hh <;> linarith
        exact ⟨he1, he2, he3⟩
      · left
        have hAxy : a * x + b < a * y + b := by
          have hh := mul_lt_mul_of_pos_left hxy ha_pos; linarith
        have hAyz : a * y + b < a * z + b := by
          have hh := mul_lt_mul_of_pos_left hyz ha_pos; linarith
        have hUxy : u * x + v < u * y + v := by
          have hh := mul_lt_mul_of_pos_left hxy hu_pos; linarith
        have hUyz : u * y + v < u * z + v := by
          have hh := mul_lt_mul_of_pos_left hyz hu_pos; linarith
        have he1 : a * x + b = u * x + v := by
          rcases hAxU with hh | hh | hh <;> rcases hUxA with hh' | hh' | hh' <;> linarith
        have he3 : a * z + b = u * z + v := by
          rcases hAzU with hh | hh | hh <;> rcases hUzA with hh' | hh' | hh' <;> linarith
        have he2 : a * y + b = u * y + v := by
          rcases hAyU with hh | hh | hh <;> linarith
        exact ⟨he1, he2, he3⟩
    rcases hcorr with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · left
      have hfact : (a - u) * (y - x) = 0 := by linear_combination e2 - e1
      have hau : a = u := by
        rcases mul_eq_zero.mp hfact with hh | hh
        · linarith
        · exfalso; linarith
      refine ⟨hau, ?_⟩
      rw [hau] at e1
      linarith
    · right
      have hfact : (a + u) * (z - x) = 0 := by linear_combination e3 - e1
      have hau : u = -a := by
        rcases mul_eq_zero.mp hfact with hh | hh
        · linarith
        · exfalso; linarith
      rw [hau] at e2 e3
      have hv : v = b + a * (x + z) := by linear_combination -e3
      have hfact2 : a * (x + z - 2 * y) = 0 := by linear_combination -hv - e2
      have hsum : x + z = 2 * y := by
        rcases mul_eq_zero.mp hfact2 with hh | hh
        · exact absurd hh ha
        · linarith
      exact ⟨hsum, hau, hv⟩
  · intro h
    intro w
    rcases h with ⟨hau, hbv⟩ | ⟨hsum, hau, hv⟩
    · subst hau; subst hbv
      exact Iff.rfl
    · have eUx : u * x + v = a * z + b := by
        rw [hau, hv]; ring
      have eUy : u * y + v = a * y + b := by
        rw [hau, hv]; linear_combination a * hsum
      have eUz : u * z + v = a * x + b := by
        rw [hau, hv]; ring
      rw [eUx, eUy, eUz]
      constructor <;> rintro (rfl | rfl | rfl) <;> simp
