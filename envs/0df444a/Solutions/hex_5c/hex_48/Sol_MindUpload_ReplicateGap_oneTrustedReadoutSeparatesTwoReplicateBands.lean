-- Prove2me | solution 1 for MindUpload.ReplicateGap.oneTrustedReadoutSeparatesTwoReplicateBands
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T15:02:24.738206+00:00
-- url     : https://prove2.me/submissions/fd78eb7f-90c0-46a9-a3ec-30cc40dbdb65

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith


def Near (e x y : ℝ) : Prop := x-e ≤ y ∧ y ≤ x+e

def Fits (e a b c d x : ℝ) : Prop :=
  (Near e x a ∧ Near e x b ∧ Near e x c) ∨
  (Near e x a ∧ Near e x b ∧ Near e x d) ∨
  (Near e x a ∧ Near e x c ∧ Near e x d) ∨
  (Near e x b ∧ Near e x c ∧ Near e x d)

theorem solution
    (e f a b c d : ℝ) (hf : 0 ≤ f)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hL : c-e ≤ a+e) (hR : d-e ≤ b+e) :
    (∀ x : ℝ, Fits e a b c d x ↔
      (c-e ≤ x ∧ x ≤ a+e) ∨ (d-e ≤ x ∧ x ≤ b+e)) ∧
    ((∀ x y z : ℝ, Fits e a b c d x → Fits e a b c d y →
      x ≤ a+e → d-e ≤ y → Near f z x → Near f z y → False) ↔
      2*f < d-a-2*e) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold Fits Near
    constructor
    · rintro (⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩|⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩|⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩|⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩)
      all_goals first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
      · right; right; right; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · have Fx : Fits e a b c d (a+e) := by
      unfold Fits Near; left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    have Fy : Fits e a b c d (d-e) := by
      unfold Fits Near; right; right; right; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    constructor
    · intro H
      by_contra hlt
      push_neg at hlt
      by_cases hc : d - e ≤ a + e
      · exact H (a+e) (a+e) (a+e) Fx Fx le_rfl hc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      · push_neg at hc
        exact H (a+e) (d-e) ((a+d)/2) Fx Fy le_rfl le_rfl ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · intro hlt x y z _ _ hx hy hzx hzy
      unfold Near at hzx hzy
      obtain ⟨h1,h2⟩ := hzx
      obtain ⟨h3,h4⟩ := hzy
      linarith


