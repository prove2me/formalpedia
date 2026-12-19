-- Prove2me | solution 1 for MixedPB.mixed_stage_nested
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:13:19.343673+00:00
-- url     : https://prove2.me/submissions/98a7066e-62d7-4592-b9df-370633ea6fa8

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB.StageLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_inv (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S T : Finset P)
    (h : MixedRun I rs bs S T) (hR : ∀ R ∈ rs, IsVotingRule R)
    (hB : ∀ B ∈ bs, 0 < B ∧ B ≤ I.budget) (hP : bs.Pairwise (· ≤ ·))
    (hS : ∀ B ∈ bs, costSet I S ≤ B) :
    S ⊆ T ∧ ∀ M, costSet I S ≤ M → (∀ B ∈ bs, B ≤ M) → costSet I T ≤ M := by
  induction h with
  | nil S => exact ⟨le_rfl, fun M hM _ => hM⟩
  | cons R B rs bs S T U hstep hrest ih =>
    have hRv := hR R (List.mem_cons_self ..)
    have hBB := hB B (List.mem_cons_self ..)
    have hadm : AdmissibleRuleInput I B S := ⟨hBB.1, hBB.2, hS B (List.mem_cons_self ..)⟩
    obtain ⟨hsub, hcost⟩ := hRv I B S hadm
    rw [← hstep] at hsub hcost
    obtain ⟨hPB, hPrest⟩ := List.pairwise_cons.1 hP
    obtain ⟨ih1, ih2⟩ := ih (fun R' hR' => hR R' (List.mem_cons_of_mem _ hR'))
      (fun B' hB' => hB B' (List.mem_cons_of_mem _ hB')) hPrest
      (fun B' hB' => hcost.trans (hPB B' hB'))
    refine ⟨hsub.trans ih1, fun M _ hM => ?_⟩
    exact ih2 M (hcost.trans (hM B (List.mem_cons_self ..)))
      (fun B' hB' => hM B' (List.mem_cons_of_mem _ hB'))

end MixedPB.StageLemma

open MixedPB MixedPB.StageLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (P₀ Pstar : Finset P) (R : VotingRule n P) (B : ℝ) (pre post : Finset P)
    (h : IsMixedExecution I rules budgets P₀ Pstar)
    (hs : HasStage I rules budgets P₀ Pstar R B pre post) :
    P₀ ⊆ pre ∧ pre ⊆ post ∧ post ⊆ Pstar ∧ costSet I pre ≤ B ∧ costSet I post ≤ B := by
  obtain ⟨-, ⟨hne, hBall, hpw⟩, hRall, hhead, -⟩ := h
  obtain ⟨rs₁, rs₂, bs₁, bs₂, rfl, rfl, hrun₁, hpost, hrun₂⟩ := hs
  -- the cost of P₀ is below every budget
  have hP₀ : ∀ B' ∈ bs₁ ++ B :: bs₂, costSet I P₀ ≤ B' := by
    cases hb : bs₁ ++ B :: bs₂ with
    | nil => simp at hb
    | cons b0 rest =>
      rw [hb] at hpw hhead
      have h0 := hhead b0 rfl
      intro B' hB'
      rcases List.mem_cons.1 hB' with rfl | hB'
      · exact h0
      · exact h0.trans ((List.pairwise_cons.1 hpw).1 B' hB')
  obtain ⟨hpw₁, hpw₂, hpw₁₂⟩ := List.pairwise_append.1 hpw
  obtain ⟨hBle, hpw₂'⟩ := List.pairwise_cons.1 hpw₂
  have hRmem : ∀ R' ∈ rs₁, R' ∈ rs₁ ++ R :: rs₂ := fun R' h => List.mem_append_left _ h
  have hbmem : ∀ B' ∈ bs₁, B' ∈ bs₁ ++ B :: bs₂ := fun B' h => List.mem_append_left _ h
  have hBmem : B ∈ bs₁ ++ B :: bs₂ := List.mem_append_right _ (List.mem_cons_self ..)
  have hbmem₂ : ∀ B' ∈ bs₂, B' ∈ bs₁ ++ B :: bs₂ :=
    fun B' h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  obtain ⟨h₁sub, h₁cost⟩ := run_inv I rs₁ bs₁ P₀ pre hrun₁
    (fun R' h => hRall R' (hRmem R' h)) (fun B' h => hBall B' (hbmem B' h)) hpw₁
    (fun B' h => hP₀ B' (hbmem B' h))
  have hpreB : costSet I pre ≤ B :=
    h₁cost B (hP₀ B hBmem) fun B' h => hpw₁₂ B' h B (List.mem_cons_self ..)
  have hRv := hRall R (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨hstage, hpostB⟩ := hRv I B pre ⟨(hBall B hBmem).1, (hBall B hBmem).2, hpreB⟩
  rw [← hpost] at hstage hpostB
  obtain ⟨h₂sub, -⟩ := run_inv I rs₂ bs₂ post Pstar hrun₂
    (fun R' h => hRall R' (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    (fun B' h => hBall B' (hbmem₂ B' h)) hpw₂'
    (fun B' h => hpostB.trans (hBle B' h))
  exact ⟨h₁sub, hstage, h₂sub, hpreB, hpostB⟩
