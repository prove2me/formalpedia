-- Prove2me | solution 1 for SellSuppInfo.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:03:59.206996+00:00
-- url     : https://prove2.me/submissions/aa92122c-4920-46b6-b165-915e20bc4cd6

import Theorems.hex_3f.hex_e3.Thm_SellSuppInfo_three_type_obstruction
import Theorems.hex_36.hex_b7.Thm_SellSuppInfo_confirm_or_correct_efficient
import Theorems.hex_94.hex_a6.Thm_SellSuppInfo_confirm_or_correct_value_bound
import Theorems.hex_1e.hex_28.Thm_SellSuppInfo_exists_confirm_or_correct

open SellSuppInfo

private theorem sufficient {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (h : MatchingUtility D) (a : Set (Ω × unitInterval) → A) (ha : IsInterimSelection D a)
    (T : Set (Signal Ω)) :
    (∀ σ : Signal Ω → Signal Ω, (∀ π ∈ T, IsConfirmOrCorrect D a π (σ π)) →
      IsFeasibleMenu D T σ (fun π => Ubar D - U D π) ∧
      ∀ π ∈ T, Ujoin D (σ π) π = Ubar D) ∧ FullSurplusExtraction D T := by
  classical
  constructor
  case left =>
    intro σ hc
    have eff (π) (hp : π ∈ T) := confirm_or_correct_efficient D a π (σ π) (hc π hp)
    refine ⟨⟨?_,?_⟩,eff⟩
    · intro π hp q hq
      have hq' := confirm_or_correct_value_bound D h a ha q (σ q) π (hc q hq)
      rw [show V D (σ π) π = Ubar D - U D π by rw [V,eff π hp]]
      linarith
    · intro π hp
      simp [V,eff π hp]
  case right =>
    choose σ hc using exists_confirm_or_correct D a
    have eff (π) := confirm_or_correct_efficient D a π (σ π) (hc π)
    refine ⟨σ,fun π => Ubar D - U D π,⟨?_,?_⟩,fun π _ => ⟨eff π,rfl⟩⟩
    · intro π _ q _
      have hq := confirm_or_correct_value_bound D h a ha q (σ q) π (hc q)
      rw [show V D (σ π) π = Ubar D - U D π by rw [V,eff]]
      linarith
    · intro π _
      simp [V,eff]

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) :
    (MatchingUtility D →
      ∀ a : Set (Ω × unitInterval) → A, IsInterimSelection D a →
        (∀ π : Signal Ω, ∃ σc : Signal Ω, IsConfirmOrCorrect D a π σc) ∧
        ∀ T : Set (Signal Ω), T.Finite →
          (∀ σ : Signal Ω → Signal Ω, (∀ π ∈ T, IsConfirmOrCorrect D a π (σ π)) →
            IsFeasibleMenu D T σ (fun π => Ubar D - U D π) ∧
              ∀ π ∈ T, Ujoin D (σ π) π = Ubar D) ∧
          FullSurplusExtraction D T) ∧
    (Function.Surjective D.aStar →
      (∀ T : Set (Signal Ω), T.Finite → FullSurplusExtraction D T) →
        MatchingUtility D)  := by
  classical
  constructor
  · intro h a ha
    exact ⟨exists_confirm_or_correct D a,fun T _ => sufficient D h a ha T⟩
  · intro hs he
    by_contra hn
    obtain ⟨p,q,r,hob⟩ := three_type_obstruction D hs hn
    let T : Set (Signal Ω) := {p,q,r}
    have hp : p ∈ T := by simp [T]
    have hq : q ∈ T := by simp [T]
    have hr : r ∈ T := by simp [T]
    obtain ⟨σ,t,⟨ic,_⟩,eff⟩ := he T (by simp [T])
    have cap (s) (h : s ∈ T) : V D (σ p) s ≤ Ubar D - U D p := by
      have hh := ic s h p hp
      rw [show V D (σ s) s = Ubar D - U D s by rw [V,(eff s h).1],
        (eff s h).2,(eff p hp).2] at hh
      linarith
    rcases hob (σ p) (eff p hp).1 with h|h
    · exact (cap q hq).not_gt h
    · exact (cap r hr).not_gt h
