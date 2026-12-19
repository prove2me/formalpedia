-- Prove2me | solution 1 for MixedPB.greedy_leaves_voter_unrepresented_greedy_cc_covers_all
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:09:20.800375+00:00
-- url     : https://prove2.me/submissions/bcfe1a6c-1e5e-4cb4-93d4-dfc161a71cfa

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

set_option autoImplicit false

namespace MixedPB
namespace GreedyVsCC

/-- Voters 0, 1 approve projects 0 and 1; voter 2 approves project 2; unit costs; budget 2. -/
noncomputable def inst : Instance 3 (Fin 3) where
  budget := 2
  approvals := ![{0, 1}, {0, 1}, {2}]
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; norm_num
  support_nonempty := by intro p; fin_cases p <;> decide

lemma appr : inst.approvals = ![{0, 1}, {0, 1}, {2}] := rfl

lemma card_sup (q : Fin 3) : (supporters inst q).card = if q = 2 then 1 else 2 := by
  fin_cases q <;> simp only [supporters, appr] <;> decide

lemma costSet_eq (S : Finset (Fin 3)) : costSet inst S = S.card := by
  simp [costSet, inst]

lemma aff_iff (S : Finset (Fin 3)) (q : Fin 3) :
    AffordableAt inst 2 S q ↔ q ∉ S ∧ S.card + 1 ≤ 2 := by
  unfold AffordableAt
  rw [costSet_eq]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; simp [inst] at h2; exact_mod_cast (by linarith : (S.card : ℝ) + 1 ≤ 2)
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; simp [inst]; exact_mod_cast h2

/-- Standard Greedy never selects project 2 when starting inside `{0, 1}`. -/
lemma greedy_inv {S T : Finset (Fin 3)} (h : GreedyRun inst 2 .standard S T) :
    S ⊆ {0, 1} → T ⊆ {0, 1} := by
  induction h with
  | stop S _ => exact id
  | stop_early S p hv _ _ => exact id
  | step_standard S T p _ hmax _ ih =>
    intro hS
    apply ih
    have hp : p ≠ 2 := by
      rintro rfl
      obtain ⟨haff, hmx⟩ := hmax
      rw [aff_iff] at haff
      -- some project of {0,1} is unselected and affordable, with more support
      have hcard : S.card ≤ 1 := by omega
      have hx : ∃ x ∈ ({0, 1} : Finset (Fin 3)), x ∉ S := by
        by_contra hall; push Not at hall
        have : ({0, 1} : Finset (Fin 3)) ⊆ S := hall
        have := Finset.card_le_card this
        simp at this; omega
      obtain ⟨x, hx01, hxS⟩ := hx
      have hxa : AffordableAt inst 2 S x := (aff_iff S x).2 ⟨hxS, by omega⟩
      have := hmx x hxa
      rw [card_sup, card_sup] at this
      have hx2 : x ≠ 2 := by fin_cases x <;> simp_all
      simp [hx2] at this
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · fin_cases x <;> simp_all
    · exact hS hx
  | step_early S T p hv _ _ _ _ => exact absurd hv (by decide)

/-- Greedy-CC reachable states from `∅`. -/
def Good (S : Finset (Fin 3)) : Prop :=
  S = ∅ ∨ S = {0} ∨ S = {1} ∨ ∀ i, (inst.approvals i ∩ S).Nonempty

lemma score_eq (S : Finset (Fin 3)) (q : Fin 3) :
    greedyCCScore inst S q =
      ((supporters inst q).filter fun i => inst.approvals i ∩ S = ∅).card := by
  simp [greedyCCScore, inst]

lemma cc_inv {S T : Finset (Fin 3)} (h : GreedyCCRun inst 2 S T) :
    Good S → ∀ i, (inst.approvals i ∩ T).Nonempty := by
  induction h with
  | stop S hstop =>
    intro hg
    rcases hstop with hex | hall
    · rcases hg with rfl | rfl | rfl | hall
      · have := hex 2 (by simp); rw [costSet_eq] at this; simp [inst] at this
      · have := hex 2 (by simp); rw [costSet_eq] at this; simp [inst] at this; norm_num at this
      · have := hex 2 (by simp); rw [costSet_eq] at this; simp [inst] at this; norm_num at this
      · exact hall
    · exact hall
  | step S T p hunrep haff hmax _ ih =>
    intro hg
    apply ih
    obtain ⟨u, hu⟩ := hunrep
    rcases hg with rfl | rfl | rfl | hall
    · -- from ∅ the selected project is 0 or 1
      have h0 := hmax 0 ((aff_iff ∅ 0).2 ⟨by simp, by simp⟩)
      rw [score_eq, score_eq] at h0
      fin_cases p
      · right; left; rfl
      · right; right; left; rfl
      · exfalso
        have : ((supporters inst 0).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 2 := by
          simp only [Finset.inter_empty, Finset.filter_true]; rw [card_sup]; simp
        have h2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 1 := by
          simp only [Finset.inter_empty, Finset.filter_true]; rw [card_sup]; simp
        simp only [Fin.reduceFinMk] at h0
        rw [this, h2] at h0; norm_num at h0
    · -- from {0}: project 2 has score 1, projects 0/1 score 0
      have h2a : AffordableAt inst 2 {0} 2 := (aff_iff {0} 2).2 ⟨by decide, by simp⟩
      have h0 := hmax 2 h2a
      rw [score_eq, score_eq] at h0
      fin_cases p
      · exact absurd haff.1 (by simp)
      · exfalso
        have e1 : ((supporters inst 1).filter fun i => inst.approvals i ∩ {0} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {0} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h0
        rw [e1, e2] at h0; norm_num at h0
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · have h2a : AffordableAt inst 2 {1} 2 := (aff_iff {1} 2).2 ⟨by decide, by simp⟩
      have h0 := hmax 2 h2a
      rw [score_eq, score_eq] at h0
      fin_cases p
      · exfalso
        have e1 : ((supporters inst 0).filter fun i => inst.approvals i ∩ {1} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {1} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h0
        rw [e1, e2] at h0; norm_num at h0
      · exact absurd haff.1 (by simp)
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · exact absurd (hall u) (by simp [hu])

end GreedyVsCC
end MixedPB

open MixedPB MixedPB.GreedyVsCC in
theorem solution :
    ∃ (I : Instance 3 (Fin 3)),
      (∃ T, GreedyRun I I.budget .standard ∅ T) ∧
      (∀ T, GreedyRun I I.budget .standard ∅ T → ∃ i, I.approvals i ∩ T = ∅) ∧
      (∃ T, GreedyCCRun I I.budget ∅ T) ∧
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) := by
  have hB : inst.budget = 2 := rfl
  refine ⟨inst, ?_, ?_, ?_, ?_⟩
  · rw [hB]
    refine ⟨_, GreedyRun.step_standard ∅ _ 0 rfl ⟨(aff_iff ∅ 0).2 ⟨by simp, by simp⟩, ?_⟩
      (GreedyRun.step_standard {0} _ 1 rfl ⟨(aff_iff {0} 1).2 ⟨by decide, by simp⟩, ?_⟩
        (GreedyRun.stop _ ?_))⟩
    · intro q _; rw [card_sup, card_sup]; split_ifs <;> simp_all
    · intro q _; rw [card_sup, card_sup]; split_ifs <;> simp_all
    · intro q hq
      rw [costSet_eq]
      have : q = 2 := by fin_cases q <;> simp_all
      subst this
      simp [inst]
  · rw [hB]
    intro T hT
    refine ⟨2, ?_⟩
    have hsub := greedy_inv hT (by simp)
    ext x
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hx hxT
    have hx2 : x = 2 := by
      simp only [appr] at hx; simpa using hx
    subst hx2
    have := hsub hxT
    simp at this
  · rw [hB]
    have hsc0 : ∀ q, greedyCCScore inst ∅ q ≤ greedyCCScore inst ∅ 0 := by
      intro q; rw [score_eq, score_eq]
      simp only [Finset.inter_empty, Finset.filter_true]
      rw [card_sup, card_sup]; split_ifs <;> simp_all
    have hsc1 : ∀ q, greedyCCScore inst {0} q ≤ greedyCCScore inst {0} 2 := by
      intro q; rw [score_eq, score_eq]
      have e : ∀ q : Fin 3, ((supporters inst q).filter fun i => inst.approvals i ∩ {0} = ∅).card ≤
          ((supporters inst 2).filter fun i => inst.approvals i ∩ {0} = ∅).card := by
        intro q; fin_cases q <;> simp only [supporters, appr] <;> decide
      exact_mod_cast e q
    refine ⟨_, GreedyCCRun.step ∅ _ 0 ⟨0, by simp⟩ ((aff_iff ∅ 0).2 ⟨by simp, by simp⟩)
      (fun q _ => hsc0 q)
      (GreedyCCRun.step {0} _ 2 ⟨2, by simp only [appr]; decide⟩
        ((aff_iff {0} 2).2 ⟨by decide, by simp⟩) (fun q _ => hsc1 q)
        (GreedyCCRun.stop _ (Or.inr ?_)))⟩
    intro i; fin_cases i <;> simp only [appr] <;> decide
  · rw [hB]
    intro T hT
    exact cc_inv hT (Or.inl rfl)
