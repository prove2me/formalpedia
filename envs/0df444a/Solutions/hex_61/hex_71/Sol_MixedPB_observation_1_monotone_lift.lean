-- Prove2me | solution 1 for MixedPB.observation_1_monotone_lift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:31.140748+00:00
-- url     : https://prove2.me/submissions/8a8e83f3-51c5-4369-8f60-5418fa80a461

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_65.hex_b1.Def_MixedPB_Monotone

set_option autoImplicit false

namespace MixedPB

section MixedLemmas

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem mixed_run_props (I : Instance n P) {rs : List (VotingRule n P)} {bs : List ℝ}
    {S T : Finset P} (h : MixedRun I rs bs S T) (hrules : ∀ R ∈ rs, IsVotingRule R)
    (hbds : ∀ B ∈ bs, 0 < B ∧ B ≤ I.budget) (hpw : bs.Pairwise (· ≤ ·))
    (hhead : ∀ B, bs.head? = some B → costSet I S ≤ B) :
    S ⊆ T ∧ ∀ B', (∀ x ∈ bs, x ≤ B') → costSet I S ≤ B' → costSet I T ≤ B' := by
  induction h with
  | nil S => exact ⟨subset_rfl, fun B' _ h => h⟩
  | cons R B rs bs S T U hstep hrest ih =>
    have hR : IsVotingRule R := hrules R (List.mem_cons_self ..)
    have hB := hbds B (List.mem_cons_self ..)
    have hSB : costSet I S ≤ B := hhead B rfl
    have hadm : AdmissibleRuleInput I B S := ⟨hB.1, hB.2, hSB⟩
    obtain ⟨hST, hTB⟩ := hR I B S hadm
    rw [← hstep] at hST hTB
    have hpw' := List.pairwise_cons.1 hpw
    have ih' := ih (fun R' h => hrules R' (List.mem_cons_of_mem _ h))
      (fun B' h => hbds B' (List.mem_cons_of_mem _ h)) hpw'.2
      (fun B' hB' => hTB.trans (hpw'.1 B' (List.mem_of_mem_head? hB')))
    refine ⟨hST.trans ih'.1, fun B' hB' _ => ?_⟩
    exact ih'.2 B' (fun x hx => hB' x (List.mem_cons_of_mem _ hx))
      (hTB.trans (hB' B (List.mem_cons_self ..)))

/-- In a mixed execution, the output of any stage is contained in the final outcome, and the
stage input is admissible. -/
theorem mixed_stage_props (I : Instance n P) {rules : List (VotingRule n P)} {budgets : List ℝ}
    {initial final : Finset P} {R : VotingRule n P} {B : ℝ} {pre post : Finset P}
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B pre post) :
    pre ⊆ post ∧ post ⊆ final ∧ AdmissibleRuleInput I B pre := by
  obtain ⟨_, ⟨_, hbds, hpw⟩, hrules, hhead, _⟩ := hmix
  obtain ⟨rs₁, rs₂, bs₁, bs₂, hrules_eq, hb_eq, hrun1, hpost, hrun2⟩ := hstage
  subst hrules_eq hb_eq
  have hpw' := List.pairwise_append.1 hpw
  have hB := hbds B (List.mem_append_right _ (List.mem_cons_self ..))
  -- prefix
  have h1 := mixed_run_props I hrun1 (fun R' h => hrules R' (List.mem_append_left _ h))
    (fun B' h => hbds B' (List.mem_append_left _ h)) hpw'.1
    (fun B' hB' => hhead B' (by
      cases bs₁ with
      | nil => simp at hB'
      | cons x xs => simpa using hB'))
  have hinit : costSet I initial ≤ B := by
    cases bs₁ with
    | nil => exact hhead B (by simp)
    | cons x xs =>
      exact (hhead x (by simp)).trans (hpw'.2.2 x (List.mem_cons_self ..) B (List.mem_cons_self ..))
  have hpreB : costSet I pre ≤ B :=
    h1.2 B (fun x hx => hpw'.2.2 x hx B (List.mem_cons_self ..)) hinit
  have hadm : AdmissibleRuleInput I B pre := ⟨hB.1, hB.2, hpreB⟩
  have hR : IsVotingRule R := hrules R (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨hpp, hpB⟩ := hR I B pre hadm
  rw [← hpost] at hpp hpB
  have hpw2 := List.pairwise_cons.1 hpw'.2.1
  have h2 := mixed_run_props I hrun2
    (fun R' h => hrules R' (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    (fun B' h => hbds B' (List.mem_append_right _ (List.mem_cons_of_mem _ h))) hpw2.2
    (fun B' hB' => hpB.trans (hpw2.1 B' (List.mem_of_mem_head? hB')))
  exact ⟨hpp, h2.1, hadm⟩

end MixedLemmas

end MixedPB

namespace MixedPB

namespace MSObs1

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem costSet_union_le (I : Instance n P) (S T : Finset P) :
    costSet I (S ∪ T) ≤ costSet I S + costSet I T := by
  unfold costSet
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := I.cost)
  have : 0 ≤ ∑ p ∈ S ∩ T, I.cost p := Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  linarith

open Classical in
/-- Run `R` on the remaining budget `B - c(S)`, viewed as a fresh instance, and add the
result to `S`. -/
noncomputable def liftRule (R : VotingRule n P) : VotingRule n P := fun I B S =>
  if h : 0 < B - costSet I S then
    S ∪ R (I.withBudget (B - costSet I S) h) (B - costSet I S) ∅
  else S

theorem liftRule_isVotingRule (R : VotingRule n P) (hR : IsVotingRule R) :
    IsVotingRule (liftRule R) := by
  intro I B S hS
  unfold liftRule
  split_ifs with h
  · refine ⟨Finset.subset_union_left, ?_⟩
    have hadm : AdmissibleRuleInput (I.withBudget (B - costSet I S) h) (B - costSet I S) ∅ :=
      ⟨h, le_rfl, by rw [costSet, Finset.sum_empty]; exact h.le⟩
    have h2 := (hR _ _ _ hadm).2
    have h3 := costSet_union_le I S (R (I.withBudget (B - costSet I S) h) (B - costSet I S) ∅)
    have h4 : costSet (I.withBudget (B - costSet I S) h)
        (R (I.withBudget (B - costSet I S) h) (B - costSet I S) ∅) =
        costSet I (R (I.withBudget (B - costSet I S) h) (B - costSet I S) ∅) := rfl
    linarith
  · exact ⟨le_rfl, hS.2.2⟩

theorem withBudget_congr (I : Instance n P) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x = y) :
    I.withBudget x hx = I.withBudget y hy := by
  subst h; rfl

end MSObs1

end MixedPB

open MixedPB MixedPB.MSObs1 in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (X : OutcomeProperty n P) (hmono : IsMonotoneProperty X)
    (R : VotingRule n P) (hR : IsVotingRule R)
    (hfull : ∀ I : Instance n P, X I (R I I.budget ∅)) :
    ∃ R' : VotingRule n P, IsVotingRule R' ∧
      ∀ (I : Instance n P) rules budgets initial final B pre post (α : ℝ) (hα : 0 < α),
        IsMixedExecution I rules budgets initial final →
        HasStage I rules budgets initial final R' B pre post →
        AvailableShare I B pre α →
        SatisfiesAlphaBudget X I α hα final := by
  refine ⟨liftRule R, liftRule_isVotingRule R hR, ?_⟩
  intro I rules budgets initial final B pre post α hα hmix hstage hshare
  obtain ⟨-, hpost_final, -⟩ := mixed_stage_props I hmix hstage
  have hpost : post = liftRule R I B pre := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hstage; exact h
  have hB := I.budget_pos
  have hαB : α * I.budget = B - costSet I pre := by
    rw [hshare]; field_simp
  have hpos : 0 < B - costSet I pre := by rw [← hαB]; exact mul_pos hα hB
  have hpost' : post = pre ∪ R (I.withBudget (B - costSet I pre) hpos) (B - costSet I pre) ∅ := by
    rw [hpost]; unfold liftRule; rw [dif_pos hpos]
  unfold SatisfiesAlphaBudget
  rw [withBudget_congr I _ _ _ hpos hαB]
  apply hmono _ _ _ hpost_final
  rw [hpost']
  exact hmono _ _ _ Finset.subset_union_right (hfull _)
