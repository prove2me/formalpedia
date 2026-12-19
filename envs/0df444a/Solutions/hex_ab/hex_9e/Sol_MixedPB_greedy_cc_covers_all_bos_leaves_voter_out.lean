-- Prove2me | solution 1 for MixedPB.greedy_cc_covers_all_bos_leaves_voter_out
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:53:52.402928+00:00
-- url     : https://prove2.me/submissions/3657fc46-2eb6-4f20-9633-7b6572a939e5

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

set_option autoImplicit false

namespace MixedPB
namespace BOSvsGCC

/-- Voters 0, 1 approve projects 0 and 1 (cost 1 each); voter 2 approves project 2
(cost 11/10); budget 21/10. -/
noncomputable def inst : Instance 3 (Fin 3) where
  budget := 21 / 10
  approvals := ![{0, 1}, {0, 1}, {2}]
  cost := ![1, 1, 11 / 10]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma bud : inst.budget = 21 / 10 := rfl
lemma appr : inst.approvals = ![{0, 1}, {0, 1}, {2}] := rfl
lemma c0 : inst.cost 0 = 1 := rfl
lemma c1 : inst.cost 1 = 1 := rfl
lemma c2 : inst.cost 2 = 11 / 10 := rfl

lemma sup0 : supporters inst 0 = {0, 1} := by simp only [supporters, appr]; decide
lemma sup1 : supporters inst 1 = {0, 1} := by simp only [supporters, appr]; decide
lemma sup2 : supporters inst 2 = {2} := by simp only [supporters, appr]; decide

lemma cs (S : Finset (Fin 3)) : costSet inst S =
    (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then 1 else 0) +
      (if (2 : Fin 3) ∈ S then 11 / 10 else 0) := by
  unfold costSet
  have h : S = Finset.univ.filter (· ∈ S) := by ext; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [c0, c1, c2]

lemma aff_iff (S : Finset (Fin 3)) (q : Fin 3) :
    AffordableAt inst inst.budget S q ↔ q ∉ S ∧ costSet inst S + inst.cost q ≤ 21 / 10 :=
  Iff.rfl

def Good (S : Finset (Fin 3)) : Prop :=
  S = ∅ ∨ S = {0} ∨ S = {1} ∨ ∀ i, (inst.approvals i ∩ S).Nonempty

lemma score_def (S : Finset (Fin 3)) (q : Fin 3) :
    greedyCCScore inst S q =
      ((supporters inst q).filter fun i => inst.approvals i ∩ S = ∅).card / inst.cost q := rfl

lemma cc_inv {S T : Finset (Fin 3)} (h : GreedyCCRun inst inst.budget S T) :
    Good S → ∀ i, (inst.approvals i ∩ T).Nonempty := by
  induction h with
  | stop S hstop =>
    intro hg
    rcases hstop with hex | hall
    · rcases hg with rfl | rfl | rfl | hall
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · have := hex 2 (by simp); rw [cs, c2, bud] at this; simp at this; norm_num at this
      · exact hall
    · exact hall
  | step S T p hunrep haff hmax _ ih =>
    intro hg
    apply ih
    obtain ⟨u, hu⟩ := hunrep
    rcases hg with rfl | rfl | rfl | hall
    · have h2 := hmax 0 ⟨by simp, by rw [cs, c0, bud]; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · right; left; rfl
      · right; right; left; rfl
      · exfalso
        have e0 : ((supporters inst 0).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 2 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ ∅ = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e0, e2, c0, c2] at h2; norm_num at h2
    · have h2 := hmax 2 ⟨by decide, by rw [cs, c2, bud]; simp; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · exact absurd haff.1 (by simp)
      · exfalso
        have e1 : ((supporters inst 1).filter fun i => inst.approvals i ∩ {0} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {0} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e1, e2, c1, c2] at h2; norm_num at h2
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · have h2 := hmax 2 ⟨by decide, by rw [cs, c2, bud]; simp; norm_num⟩
      rw [score_def, score_def] at h2
      fin_cases p
      · exfalso
        have e1 : ((supporters inst 0).filter fun i => inst.approvals i ∩ {1} = ∅).card = 0 := by
          simp only [supporters, appr]; decide
        have e2 : ((supporters inst 2).filter fun i => inst.approvals i ∩ {1} = ∅).card = 1 := by
          simp only [supporters, appr]; decide
        simp only [Fin.reduceFinMk] at h2
        rw [e1, e2, c0, c2] at h2; norm_num at h2
      · exact absurd haff.1 (by simp)
      · right; right; right
        intro i; fin_cases i <;> simp only [appr] <;> decide
    · exact absurd (hall u) (by simp [hu])

lemma supp01' (q : Fin 3) (hq : q ≠ 2) : supporters inst q = {0, 1} := by
  fin_cases q
  · exact sup0
  · exact sup1
  · exact absurd rfl hq

lemma cost01' (q : Fin 3) (hq : q ≠ 2) : inst.cost q = 1 := by
  fin_cases q
  · rfl
  · rfl
  · exact absurd rfl hq

lemma sum3 (g : Fin 3 → ℝ) : ∑ i ∈ ({0, 1} : Finset (Fin 3)), g i = g 0 + g 1 := by
  rw [Finset.sum_pair (by decide)]

lemma card_pos' (q : Fin 3) : (0 : ℝ) < (supporters inst q).card := by
  exact_mod_cast Finset.card_pos.mpr (inst.support_nonempty q)

/-- Every BOS ratio of `q` is at least `1 / |N_q|`. -/
lemma ratio_ge (b : Fin 3 → ℝ) (q : Fin 3) (α ρ : ℝ)
    (h : BOSAffordable inst b q α ρ) : 1 / ((supporters inst q).card : ℝ) ≤ ρ / α := by
  obtain ⟨hα, hα1, hρ, he⟩ := h
  have hN := card_pos' q
  have hc := inst.cost_pos q
  have hle : α * inst.cost q ≤ (supporters inst q).card * (α * ρ * inst.cost q) := by
    rw [he]
    calc ∑ i ∈ supporters inst q, min (b i) (α * ρ * inst.cost q)
        ≤ ∑ _i ∈ supporters inst q, α * ρ * inst.cost q :=
          Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = _ := by simp [Finset.sum_const]
  have h1 : 1 ≤ (supporters inst q).card * ρ := by
    have : α * inst.cost q * 1 ≤ α * inst.cost q * ((supporters inst q).card * ρ) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  rw [div_le_div_iff₀ hN hα]
  nlinarith

noncomputable def b0 : Fin 3 → ℝ := fun _ => 7 / 10
noncomputable def b1 : Fin 3 → ℝ := ![1 / 5, 1 / 5, 7 / 10]
noncomputable def b2 : Fin 3 → ℝ := ![0, 0, 7 / 10]

lemma upd1 : bosUpdate inst b0 0 (1 / 2) = b1 := by
  funext i
  simp only [bosUpdate, sup0, c0]
  fin_cases i <;> simp [b0, b1] <;> norm_num

lemma upd2 : bosUpdate inst b1 1 (1 / 2) = b2 := by
  funext i
  simp only [bosUpdate, sup1, c1]
  fin_cases i <;> simp [b1, b2] <;> norm_num

lemma card_le_two (q : Fin 3) : ((supporters inst q).card : ℝ) ≤ 2 := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
  rcases hq with rfl | rfl | rfl
  · rw [sup0]; norm_num
  · rw [sup1]; norm_num
  · rw [sup2]; norm_num

lemma aff1 : BOSAffordable inst b0 0 1 (1 / 2) := by
  refine ⟨by norm_num, le_rfl, by norm_num, ?_⟩
  rw [sup0, sum3, c0]; simp [b0]; norm_num

lemma aff2 : BOSAffordable inst b1 1 (2 / 5) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [sup1, sum3, c1]; simp [b1]; norm_num

lemma min1 (q : Fin 3) (α' ρ' : ℝ) (h : BOSAffordable inst b0 q α' ρ') :
    (1 / 2 : ℝ) / 1 ≤ ρ' / α' := by
  have h1 := ratio_ge b0 q α' ρ' h
  have h2 := card_le_two q
  have hN := card_pos' q
  calc (1 / 2 : ℝ) / 1 = 1 / 2 := by norm_num
    _ ≤ 1 / ((supporters inst q).card : ℝ) := one_div_le_one_div_of_le hN h2
    _ ≤ _ := h1

lemma min2_p1 (α' ρ' : ℝ) (h : BOSAffordable inst b1 1 α' ρ') : (1 / 2 : ℝ) / (2 / 5) ≤ ρ' / α' := by
  obtain ⟨hα, -, hρ, he⟩ := h
  rw [sup1, sum3, c1] at he
  simp only [b1, mul_one] at he
  simp at he
  have hm := min_le_left (1 / 5 : ℝ) (α' * ρ')
  have hm2 := min_le_right (1 / 5 : ℝ) (α' * ρ')
  have hα' : α' ≤ 2 / 5 := by linarith
  have hρ' : 1 / 2 ≤ ρ' := by
    by_contra hc; push Not at hc
    have : α' ≤ 2 * (α' * ρ') := by linarith
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) hα]
  nlinarith

lemma min2_p2 (α' ρ' : ℝ) (h : BOSAffordable inst b1 2 α' ρ') : (1 / 2 : ℝ) / (2 / 5) ≤ ρ' / α' := by
  obtain ⟨hα, -, hρ, he⟩ := h
  rw [sup2, c2] at he
  simp [b1] at he
  have hm := min_le_left (7 / 10 : ℝ) (α' * ρ' * (11 / 10))
  have hm2 := min_le_right (7 / 10 : ℝ) (α' * ρ' * (11 / 10))
  have hα' : α' ≤ 7 / 11 := by linarith
  have hρ' : 1 ≤ ρ' := by
    by_contra hc; push Not at hc
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) hα]
  nlinarith

lemma bos_run : BOSRun inst inst.budget b0 ∅ b2 {1, 0} := by
  refine BOSRun.step b0 ∅ b2 {1, 0} 0 1 (1 / 2) ⟨by simp, by rw [cs, c0, bud]; norm_num⟩ aff1
    (fun q α' ρ' _ h => min1 q α' ρ' h) ?_
  rw [upd1]
  refine BOSRun.step b1 {0} b2 {1, 0} 1 (2 / 5) (1 / 2)
    ⟨by decide, by rw [cs, c1, bud]; simp; norm_num⟩ aff2 ?_ ?_
  · intro q α' ρ' hq h
    have hq12 : q = 1 ∨ q = 2 := by
      have := hq.1; fin_cases q <;> simp_all
    rcases hq12 with rfl | rfl
    · exact min2_p1 α' ρ' h
    · exact min2_p2 α' ρ' h
  · rw [upd2]
    refine BOSRun.stop b2 _ (Or.inl ?_)
    intro p hp
    have hp2 : p = 2 := by fin_cases p <;> simp_all
    subst hp2
    rw [cs, c2, bud]; simp; norm_num

end BOSvsGCC
end MixedPB

open MixedPB MixedPB.BOSvsGCC in
theorem solution :
    ∃ I : Instance 3 (Fin 3),
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
      ∃ bf Q, BOSRun I I.budget (fun _ => I.budget / 3) ∅ bf Q ∧
        ∃ i, I.approvals i ∩ Q = ∅ := by
  refine ⟨inst, fun T h => cc_inv h (Or.inl rfl), b2, {1, 0}, ?_, 2, ?_⟩
  · have hb : (fun _ : Fin 3 => inst.budget / 3) = b0 := by
      funext _; rw [bud]; simp [b0]; norm_num
    rw [hb]; exact bos_run
  · rw [appr]; decide
