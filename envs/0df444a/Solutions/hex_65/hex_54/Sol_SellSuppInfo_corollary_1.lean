-- Prove2me | solution 1 for SellSuppInfo.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:01:50.871256+00:00
-- url     : https://prove2.me/submissions/972f85ba-e71f-498b-b7dc-9babc638f7e3

import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening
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

theorem solution {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (hA : Fintype.card A = 2) :
    ∀ T : Set (Signal Ω), T.Finite → FullSurplusExtraction D T := by
  classical
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hm : MatchingUtility D := by
    intro ω b c hb hc
    obtain ⟨d,_,hu⟩ := (Nat.card_eq_two_iff' (D.aStar ω)).mp (by rwa [Nat.card_eq_fintype_card])
    rw [hu b hb,hu c hc]
  have select (s) : ∃ b : A, ∀ c, payoffAt D s c ≤ payoffAt D s b := by
    obtain ⟨b,_,hb⟩ := Finset.univ.exists_max_image (payoffAt D s) Finset.univ_nonempty
    exact ⟨b,fun c => hb c (Finset.mem_univ _)⟩
  choose a ha using select
  intro T _
  exact (sufficient D hm a ha T).2
