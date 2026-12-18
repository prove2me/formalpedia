-- Prove2me | solution 1 for MixedPB.corollary_2_ex_ante_budget_increase
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:57:04.59186+00:00
-- url     : https://prove2.me/submissions/341d0686-d80c-4026-88a9-e16f11d73eae

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

namespace T3C

universe u

/-- Projects: `q0` (cost 2), `p1`, `p2` (cost 3), `f1` (cost 8), `f2` (cost 10). -/
abbrev PP : Type u := ULift.{u} (Fin 5)

def q0 : PP.{u} := ⟨0⟩
def p1 : PP.{u} := ⟨1⟩
def p2 : PP.{u} := ⟨2⟩
def f1 : PP.{u} := ⟨3⟩
def f2 : PP.{u} := ⟨4⟩

/-- Voters: `0` heavy, `1,2,3` light, `4,5,6` outsiders. -/
def A : Fin 7 → Finset PP.{u} :=
  ![{q0, p1, p2, f1}, {p1, p2, f2}, {p1, p2, f2}, {p1, p2, f2}, {f1}, {f1}, {f1}]

noncomputable def cv : Fin 5 → ℝ := ![2, 3, 3, 8, 10]
noncomputable def c (p : PP.{u}) : ℝ := cv p.down

theorem c_pos (p : PP.{u}) : 0 < c p := by
  rcases p with ⟨p⟩; fin_cases p <;> simp [c, cv]

theorem supp_ne (p : PP.{u}) : (Finset.univ.filter fun i => p ∈ A i).Nonempty := by
  rcases p with ⟨p⟩
  fin_cases p
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨1, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩

noncomputable def I0 : Instance 7 PP.{u} where
  budget := 28
  approvals := A
  cost := c
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := c_pos
  support_nonempty := supp_ne

theorem I0_app : I0.{u}.approvals = A := rfl
theorem I0_cost : I0.{u}.cost = c := rfl
theorem I0_budget : I0.{u}.budget = 28 := rfl

theorem cq0 : c q0.{u} = 2 := by simp [c, cv, q0]
theorem cp1 : c p1.{u} = 3 := by simp [c, cv, p1]
theorem cp2 : c p2.{u} = 3 := by simp [c, cv, p2]
theorem cf1 : c f1.{u} = 8 := by simp [c, cv, f1]
theorem cf2 : c f2.{u} = 10 := by simp [c, cv, f2]

theorem ne_list : q0.{u} ≠ p1 ∧ q0.{u} ≠ p2 ∧ q0.{u} ≠ f1 ∧ q0.{u} ≠ f2 ∧ p1.{u} ≠ p2 ∧
    p1.{u} ≠ f1 ∧ p1.{u} ≠ f2 ∧ p2.{u} ≠ f1 ∧ p2.{u} ≠ f2 ∧ f1.{u} ≠ f2 := by
  simp [q0, p1, p2, f1, f2]

theorem supp_q0 : supporters I0.{u} q0 = {0} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_p1 : supporters I0.{u} p1 = {0, 1, 2, 3} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_p2 : supporters I0.{u} p2 = {0, 1, 2, 3} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_f1 : supporters I0.{u} f1 = {0, 4, 5, 6} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_f2 : supporters I0.{u} f2 = {1, 2, 3} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem cases_PP (p : PP.{u}) : p = q0 ∨ p = p1 ∨ p = p2 ∨ p = f1 ∨ p = f2 := by
  rcases p with ⟨p⟩; fin_cases p <;> simp [q0, p1, p2, f1, f2]

def pre : Finset PP.{u} := {q0}
def fin3 : Finset PP.{u} := insert f2 (insert f1 {q0})

theorem costSet_pre : costSet I0.{u} pre = 2 := by
  simp [costSet, pre, I0_cost, cq0]

theorem costSet_fin3 : costSet I0.{u} fin3 = 20 := by
  have h := ne_list.{u}
  rw [costSet, fin3, Finset.sum_insert (by simp [h.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.symm]),
    Finset.sum_insert (by simp [h.2.2.1.symm]), Finset.sum_singleton]
  simp [I0_cost, cq0, cf1, cf2]; norm_num

/-! ### The two voting rules -/

open Classical in
/-- A voting rule that adds `q0` whenever that stays within the budget. -/
noncomputable def GR : VotingRule 7 PP.{u} := fun I B S =>
  if costSet I (S ∪ {q0}) ≤ B then S ∪ {q0} else S

open Classical in
/-- A voting rule that adds `f1, f2` whenever that stays within the budget. -/
noncomputable def MR : VotingRule 7 PP.{u} := fun I B S =>
  if costSet I (S ∪ {f1, f2}) ≤ B then S ∪ {f1, f2} else S

theorem GR_rule : IsVotingRule GR.{u} := by
  intro I B S h
  unfold GR
  split_ifs with hc
  · exact ⟨Finset.subset_union_left, hc⟩
  · exact ⟨le_rfl, h.2.2⟩

theorem MR_rule : IsVotingRule MR.{u} := by
  intro I B S h
  unfold MR
  split_ifs with hc
  · exact ⟨Finset.subset_union_left, hc⟩
  · exact ⟨le_rfl, h.2.2⟩

theorem GR_val : GR I0.{u} 2 ∅ = pre := by
  unfold GR
  rw [if_pos (by rw [Finset.empty_union]; exact (costSet_pre).le)]
  rfl

theorem MR_val : MR I0.{u} 28 pre = fin3 := by
  have hu : pre.{u} ∪ {f1, f2} = fin3 := by
    ext x; simp [pre, fin3]; tauto
  unfold MR
  rw [hu, if_pos (by rw [costSet_fin3]; norm_num)]

theorem mixed : IsMixedExecution I0.{u} [GR, MR] [2, 28] ∅ fin3 := by
  refine ⟨rfl, ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro B hB; simp at hB; rcases hB with rfl | rfl <;> simp [I0_budget] <;> norm_num
  · simp; norm_num
  · intro R hR; simp at hR; rcases hR with rfl | rfl
    · exact GR_rule
    · exact MR_rule
  · intro B hB; simp at hB; subst hB; simp [costSet]
  · exact MixedRun.cons _ _ _ _ _ _ _ GR_val.symm
      (MixedRun.cons _ _ _ _ _ _ _ MR_val.symm (MixedRun.nil _))

/-! ### Greedy -/

theorem greedy : IsGreedyOutcome I0.{u} .standard 2 ∅ pre := by
  have hins : insert q0.{u} (∅ : Finset PP.{u}) = pre := by simp [pre]
  refine GreedyRun.step_standard _ _ q0 rfl ⟨⟨by simp, by simp [costSet, I0_cost, cq0]⟩, ?_⟩ ?_
  · intro q hq
    have h2 := hq.2
    simp only [costSet, Finset.sum_empty, zero_add, I0_cost] at h2
    rcases cases_PP q with rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    all_goals simp [cp1, cp2, cf1, cf2] at h2 <;> norm_num at h2
  · rw [hins]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    linarith [I0.cost_pos p]

/-! ### Equal split, pre-allocation profile, minimum share -/

noncomputable def π0 : Fin 7 → ℝ := equalSplitPayment I0.{u} pre
noncomputable def b0 : Fin 7 → ℝ := ![2, 4, 4, 4, 4, 4, 4]

theorem π0_val : π0.{u} = ![2, 0, 0, 0, 0, 0, 0] := by
  funext i
  unfold π0 equalSplitPayment
  fin_cases i <;> simp [pre, I0_app, A, I0_cost, supp_q0, cq0, ne_list]

theorem rebalanced_of_const (I : Instance 7 PP.{u}) (α L : ℝ) (π b : Fin 7 → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * I.budget) (hL : ∀ i, π i + b i = L) :
    IsRebalanced I α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨0, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have h1 : ∑ _i : Fin 7, L' ≤ ∑ i : Fin 7, (π i + b' i) :=
    Finset.sum_le_sum fun i _ => hL'.1 i
  have h2 : ∑ i : Fin 7, (π i + b' i) = ∑ i : Fin 7, (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb'.2, hsum]
  rw [h2, Finset.sum_congr rfl (fun i _ => hL i)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

theorem profile :
    IsPreallocationProfile I0.{u} pre ((28 - costSet I0.{u} pre) / I0.{u}.budget) π0 b0 := by
  rw [costSet_pre, I0_budget]
  refine ⟨by norm_num, ⟨fun i => by rw [π0_val]; fin_cases i <;> simp, ?_⟩, ?_⟩
  · rw [costSet_pre, π0_val]; simp [Fin.sum_univ_succ]
  · apply rebalanced_of_const I0 _ 4 π0 b0
    · intro i; fin_cases i <;> simp [b0]
    · simp [b0, Fin.sum_univ_succ, I0_budget]; norm_num
    · intro i; rw [π0_val]; fin_cases i <;> simp [b0] <;> norm_num

theorem minshare : IsMinimumVoterBudgetShare I0.{u} π0 b0 1 := by
  refine ⟨4, ⟨fun i => ?_, ⟨1, ?_⟩⟩, ?_⟩
  · rw [π0_val]; fin_cases i <;> simp [b0] <;> norm_num
  · rw [π0_val]; simp [b0]
  · rw [I0_budget]; norm_num

/-! ### MES -/

noncomputable def r1 : Fin 7 → ℝ := ![0, 4, 4, 4, 2, 2, 2]
noncomputable def r2 : Fin 7 → ℝ := ![0, 2 / 3, 2 / 3, 2 / 3, 2, 2, 2]

noncomputable def s0 : MESState 7 PP.{u} := ⟨pre, b0⟩
noncomputable def s1 : MESState 7 PP.{u} := ⟨insert f1 pre, r1⟩
noncomputable def s2 : MESState 7 PP.{u} := ⟨fin3, r2⟩

/-- Any MES rate of a project with at most `k` supporters is at least `1/k`. -/
theorem rate_ge_card (s : MESState 7 PP.{u}) (q : PP.{u}) (σ : ℝ)
    (h : MESRate I0 I0.cost s q σ) :
    1 ≤ ((supporters I0 q).card : ℝ) * σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hle : ∑ i ∈ supporters I0 q, min (s.remaining i) (σ * I0.cost q) ≤
      ∑ _i ∈ supporters I0 q, σ * I0.cost q :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hc := I0.cost_pos q
  nlinarith

theorem rate_ge_quarter (s : MESState 7 PP.{u}) (q : PP.{u}) (hq : q ≠ q0) (σ : ℝ)
    (h : MESRate I0 I0.cost s q σ) : 1 / 4 ≤ σ := by
  have h1 := rate_ge_card s q σ h
  have hσ := h.1
  rcases cases_PP q with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hq
  all_goals
    first
    | (rw [supp_p1] at h1; simp at h1; linarith)
    | (rw [supp_p2] at h1; simp at h1; linarith)
    | (rw [supp_f1] at h1; simp at h1; linarith)
    | (rw [supp_f2] at h1; simp at h1; linarith)

theorem rate_f1 : MESRate I0.{u} I0.cost s0 f1 (1 / 4) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_f1, I0_cost, cf1]
  simp [s0, b0, Finset.sum_insert]; norm_num

theorem select1 : MESSelects I0.{u} I0.cost s0 f1 (1 / 4) := by
  refine ⟨⟨by simp [s0, pre, ne_list.2.2.1.symm], ?_⟩,
    ⟨rate_f1, fun σ hσ => rate_ge_quarter s0 f1 (ne_list.2.2.1.symm) σ hσ⟩, ?_⟩
  · unfold SupporterFunds; rw [supp_f1, I0_cost, cf1]
    simp [s0, b0, Finset.sum_insert]; norm_num
  · intro q σ hq hσ
    have hq0 : q ≠ q0 := by
      rintro rfl; exact hq.1 (by simp [s0, pre])
    exact rate_ge_quarter s0 q hq0 σ hσ.1

theorem next1 : s1.{u} = mesNext I0 I0.cost s0 f1 (1 / 4) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq, true_and]
  funext i
  rw [supp_f1, I0_cost, cf1]
  fin_cases i <;> simp [r1, b0] <;> norm_num

theorem rate_ge_third (q : PP.{u}) (hq : q = p1 ∨ q = p2 ∨ q = f2) (σ : ℝ)
    (h : MESRate I0 I0.cost s1 q σ) : 1 / 3 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hc := I0.cost_pos q
  by_contra hlt; push_neg at hlt
  rcases hq with rfl | rfl | rfl
  · rw [supp_p1] at hsum
    simp [s1, r1, Finset.sum_insert] at hsum
    rw [I0_cost, cp1] at hsum
    rw [min_eq_left (by nlinarith : (0:ℝ) ≤ σ * 3),
      min_eq_right (by linarith : σ * 3 ≤ 4)] at hsum
    linarith
  · rw [supp_p2] at hsum
    simp [s1, r1, Finset.sum_insert] at hsum
    rw [I0_cost, cp2] at hsum
    rw [min_eq_left (by nlinarith : (0:ℝ) ≤ σ * 3),
      min_eq_right (by linarith : σ * 3 ≤ 4)] at hsum
    linarith
  · rw [supp_f2] at hsum
    simp [s1, r1, Finset.sum_insert] at hsum
    rw [I0_cost, cf2] at hsum
    rw [min_eq_right (by linarith : σ * 10 ≤ 4)] at hsum
    linarith

theorem rate_f2 : MESRate I0.{u} I0.cost s1 f2 (1 / 3) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_f2, I0_cost, cf2]
  simp [s1, r1, Finset.sum_insert]; norm_num

theorem select2 : MESSelects I0.{u} I0.cost s1 f2 (1 / 3) := by
  have hne := ne_list.{u}
  refine ⟨⟨by simp [s1, pre, hne.2.2.2.2.2.2.2.2.2.symm, hne.2.2.2.1.symm], ?_⟩,
    ⟨rate_f2, fun σ hσ => rate_ge_third f2 (by simp) σ hσ⟩, ?_⟩
  · unfold SupporterFunds; rw [supp_f2, I0_cost, cf2]
    simp [s1, r1, Finset.sum_insert]; norm_num
  · intro q σ hq hσ
    have hq' : q = p1 ∨ q = p2 ∨ q = f2 := by
      have h1 := hq.1
      simp only [s1, pre, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases cases_PP q with rfl | rfl | rfl | rfl | rfl <;> simp_all
    exact rate_ge_third q hq' σ hσ.1

theorem next2 : s2.{u} = mesNext I0 I0.cost s1 f2 (1 / 3) := by
  simp only [s2, mesNext, s1, MESState.mk.injEq]
  refine ⟨by simp [fin3, pre], ?_⟩
  funext i
  rw [supp_f2, I0_cost, cf2]
  fin_cases i <;> simp [r1, r2] <;> norm_num

theorem terminal : MESTerminal I0.{u} s2 := by
  intro p hp
  have hp' : p = p1 ∨ p = p2 := by
    simp only [s2, fin3, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases cases_PP p with rfl | rfl | rfl | rfl | rfl <;> simp_all
  unfold SupporterFunds
  rcases hp' with rfl | rfl
  · rw [supp_p1, I0_cost, cp1]; simp [s2, r2, Finset.sum_insert]; norm_num
  · rw [supp_p2, I0_cost, cp2]; simp [s2, r2, Finset.sum_insert]; norm_num

theorem mes : IsCostMESOutcome I0.{u} pre b0 fin3 :=
  ⟨s2, MESRun.step s0 s1 s2 f1 (1 / 4) select1 next1
    (MESRun.step s1 s2 s2 f2 (1 / 3) select2 next2 (MESRun.refl _)), terminal, rfl⟩

/-! ### The EJR+ up to 2 violation -/

theorem not_ejr : ¬ EJRPlusK I0.{u} 1 2 fin3 := by
  intro h
  have hne := ne_list.{u}
  have hQ : ({p1, p2} : Finset PP.{u}) ⊆ commonApproved I0 {0, 1, 2, 3} \ fin3 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter, I0_app]
    rcases hx with rfl | rfl
    · refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [A]
      · simp [fin3, q0, p1, p2, f1, f2]
    · refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [A]
      · simp [fin3, q0, p1, p2, f1, f2]
  obtain ⟨i, hi, hlt⟩ := h {0, 1, 2, 3} ⟨0, by simp⟩ {p1, p2} hQ (by simp [hne])
  have hQc : costSet I0.{u} {p1, p2} = 6 := by
    simp [costSet, hne, I0_cost, cp1, cp2]; norm_num
  have hsat : costSatisfaction I0.{u} i fin3 = 10 := by
    unfold costSatisfaction
    rw [I0_app]
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl
    · have : fin3.{u} ∩ A 0 = {f1, q0} := by
        ext x; rcases cases_PP x with rfl | rfl | rfl | rfl | rfl <;>
          simp [fin3, A, q0, p1, p2, f1, f2]
      rw [this, costSet, Finset.sum_insert (by simp [q0, f1]), Finset.sum_singleton, I0_cost,
        cf1, cq0]; norm_num
    · have : fin3.{u} ∩ A 1 = {f2} := by
        ext x; rcases cases_PP x with rfl | rfl | rfl | rfl | rfl <;>
          simp [fin3, A, q0, p1, p2, f1, f2]
      rw [this, costSet, Finset.sum_singleton, I0_cost, cf2]
    · have : fin3.{u} ∩ A 2 = {f2} := by
        ext x; rcases cases_PP x with rfl | rfl | rfl | rfl | rfl <;>
          simp [fin3, A, q0, p1, p2, f1, f2]
      rw [this, costSet, Finset.sum_singleton, I0_cost, cf2]
    · have : fin3.{u} ∩ A 3 = {f2} := by
        ext x; rcases cases_PP x with rfl | rfl | rfl | rfl | rfl <;>
          simp [fin3, A, q0, p1, p2, f1, f2]
      rw [this, costSet, Finset.sum_singleton, I0_cost, cf2]
  rw [hQc, hsat, I0_budget] at hlt
  have hc : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
  rw [hc] at hlt
  norm_num at hlt

end T3C

end MixedPB

open MixedPB in
theorem solution :
    ¬ ((∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (P₀ : Finset P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I P₀ + α * I.budget →
      IsExAnteIncrease I P₀ α β x π b →
      IsMinimumVoterBudgetShare I π b αPlus →
      IncreasedShare I α β x ≤ αPlus ∧
        αPlus ≤ (B_MES + (x : ℝ) * β) / I.budget) ∧
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b → IsNullPayment π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P)
      (B_MES α β αPlus vstar : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b →
      IsValueBasedPayment I I.cost (B_MES + (x : ℝ) * β) pre π vstar →
      IsMinimumVoterBudgetShare I π b αPlus → IncreasedShare I α β x ≤ αPlus →
      IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES α β αPlus : ℝ) (x : ℕ)
      (laterBudgets : List ℝ) (pre mesOut final : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I (GreedyR :: MESR :: later)
        (B_G :: (B_MES + (x : ℝ) * β) :: laterBudgets) ∅ final →
      GreedyR I B_G ∅ = pre → IsGreedyOutcome I .standard B_G ∅ pre →
      MESR I (B_MES + (x : ℝ) * β) pre = mesOut →
      IsExAnteIncrease I pre α β x π b → IsEqualSplitPayment I pre π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlusK I αPlus 2 final)) := by
  intro h
  have hprof : IsExAnteIncrease MixedPB.T3C.I0.{0} MixedPB.T3C.pre (26 / 28) 1 0
      MixedPB.T3C.π0 MixedPB.T3C.b0 := by
    have := MixedPB.T3C.profile.{0}
    rw [MixedPB.T3C.costSet_pre, MixedPB.T3C.I0_budget] at this
    unfold IsExAnteIncrease IncreasedShare
    rw [MixedPB.T3C.I0_budget]
    convert this using 2
    norm_num
  have hBM : (28 : ℝ) = costSet MixedPB.T3C.I0.{0} MixedPB.T3C.pre + 26 / 28 * MixedPB.T3C.I0.{0}.budget := by
    rw [MixedPB.T3C.costSet_pre, MixedPB.T3C.I0_budget]; norm_num
  have e : (28 : ℝ) + ((0 : ℕ) : ℝ) * 1 = 28 := by norm_num
  apply MixedPB.T3C.not_ejr
  refine h.2.2.2 MixedPB.T3C.I0 MixedPB.T3C.GR MixedPB.T3C.MR [] 2 28 (26 / 28) 1 1 0 []
    MixedPB.T3C.pre MixedPB.T3C.fin3 MixedPB.T3C.fin3 MixedPB.T3C.π0 MixedPB.T3C.b0
    one_pos hBM ?_ MixedPB.T3C.GR_val MixedPB.T3C.greedy ?_ hprof rfl
    MixedPB.T3C.minshare MixedPB.T3C.mes
  · rw [e]; exact MixedPB.T3C.mixed
  · rw [e]; exact MixedPB.T3C.MR_val
