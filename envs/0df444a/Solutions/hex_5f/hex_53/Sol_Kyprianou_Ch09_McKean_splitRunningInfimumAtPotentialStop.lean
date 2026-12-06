-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.splitRunningInfimumAtPotentialStop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:03:15.223164+00:00
-- url     : https://prove2.me/submissions/535d1031-c289-4472-969e-a1d23a1672bb

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open Set
open scoped NNReal
set_option autoImplicit false

/-- An inclusive running infimum is no greater than the infimum rebased
at a time within the horizon. It equals that rebased infimum if the
contact point is no higher than any earlier value. The infima truncated
at a reward level likewise agree if earlier values are at least that level. -/
theorem solution (f : ℝ≥0 → ℝ) (t : ℝ≥0) (T : WithTop ℝ≥0)
    (hT : (t : WithTop ℝ≥0) ≤ T)
    (hBdd : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})) :
    let I := sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})
    let R := T - (t : WithTop ℝ≥0)
    let J := sInf ((fun u : ℝ≥0 => f (t + u) - f t) ''
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ R})
    I ≤ f t + J ∧ ((∀ s < t, f t ≤ f s) → I = f t + J) ∧
      (∀ a : ℝ, (∀ s < t, a ≤ f s) → min a I = min a (f t + J)) := by
  intro I R J
  have hzero : (0 : WithTop ℝ≥0) ≤ R := bot_le
  have hR (u : ℝ≥0) : (u : WithTop ℝ≥0) ≤ R ↔ ((t + u : ℝ≥0) : WithTop ℝ≥0) ≤ T := by
    induction T using WithTop.recTopCoe with
    | top =>
      change (u : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0) - (t : WithTop ℝ≥0) ↔
        ((t + u : ℝ≥0) : WithTop ℝ≥0) ≤ ⊤
      rw [WithTop.top_sub_coe]
      simp only [le_top]
    | coe T =>
      change (u : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) - (t : WithTop ℝ≥0) ↔
        ((t + u : ℝ≥0) : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)
      rw [← WithTop.coe_sub, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact le_tsub_iff_left (WithTop.coe_le_coe.mp hT)
  have hne : ((fun u : ℝ≥0 => f (t + u) - f t) ''
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ R}).Nonempty :=
    ⟨_, 0, hzero, rfl⟩
  have hJbdd : BddBelow ((fun u : ℝ≥0 => f (t+u) - f t) ''
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ R}) := by
    refine ⟨I - f t, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact sub_le_sub_right (csInf_le hBdd ⟨t+u,(hR u).mp hu,rfl⟩) _
  have hIJ : I ≤ f t + J := by
    have hs : I - f t ≤ J := by
      apply le_csInf hne
      rintro _ ⟨u,hu,rfl⟩
      exact sub_le_sub_right (csInf_le hBdd ⟨t+u,(hR u).mp hu,rfl⟩) _
    linarith
  have hJ : J ≤ 0 := by
    have h := csInf_le hJbdd (show f (t+0) - f t ∈ _ from ⟨0,hzero,rfl⟩)
    simpa only [add_zero, sub_self] using h
  have hAfter (s : ℝ≥0) (hst : t ≤ s) (hs : (s : WithTop ℝ≥0) ≤ T) :
      f t + J ≤ f s := by
    have hsT : t + (s - t) = s := add_tsub_cancel_of_le hst
    have hu : ((s-t : ℝ≥0) : WithTop ℝ≥0) ≤ R :=
      (hR _).2 (by simpa only [hsT] using hs)
    have h := csInf_le hJbdd (show f (t + (s-t)) - f t ∈ _ from ⟨s-t,hu,rfl⟩)
    rw [hsT] at h
    linarith
  have hInitial (b : ℝ) (hpre : ∀ s < t, b ≤ f s) (hpost : b ≤ f t + J) : b ≤ I := by
    have hTne : (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T}).Nonempty := ⟨f t,t,hT,rfl⟩
    apply le_csInf hTne
    rintro _ ⟨s,hs,rfl⟩
    by_cases hst : s < t
    · exact hpre s hst
    · exact hpost.trans (hAfter s (le_of_not_gt hst) hs)
  refine ⟨hIJ, ?_, ?_⟩
  · intro hpre
    exact le_antisymm hIJ (hInitial _ (fun s hs => by linarith [hpre s hs]) le_rfl)
  · intro a hpre
    have hMin : min a (f t + J) ≤ I :=
      hInitial _ (fun s hs => (min_le_left _ _).trans (hpre s hs)) (min_le_right _ _)
    exact le_antisymm (min_le_min le_rfl hIJ) (le_min (min_le_left _ _) hMin)
