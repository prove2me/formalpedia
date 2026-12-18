-- Prove2me | solution 1 for MixedPB.theorem_3_fails_above_fifteen_sixteenths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:40:07.148602+00:00
-- url     : https://prove2.me/submissions/4d63a393-0088-4459-9cd6-68332bd93ac2

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

namespace T3P

universe u

/-- The admissible costs of `f2`. -/
def D : Type := {x : ℝ // 9 < x ∧ x ≤ 10}

variable {d : D}

/-- Projects: `q0` (cost 5/2), `p1`, `p2` (cost 3), `f1` (cost 6), `f2` (cost `d ∈ (9,10]`). -/
abbrev PP : Type u := ULift.{u} (Fin 5)

def q0 : PP.{u} := ⟨0⟩
def p1 : PP.{u} := ⟨1⟩
def p2 : PP.{u} := ⟨2⟩
def f1 : PP.{u} := ⟨3⟩
def f2 : PP.{u} := ⟨4⟩

/-- Voters: `0` heavy, `1,2,3` light, `4,5,6` outsiders. -/
def A : Fin 7 → Finset PP.{u} :=
  ![{q0, p1, p2, f1}, {p1, p2, f2}, {p1, p2, f2}, {p1, p2, f2}, {f1}, {f1}, {f1}]

noncomputable def cv (d : D) : Fin 5 → ℝ := ![5 / 2, 3, 3, 6, d.1]
noncomputable def c (d : D) (p : PP.{u}) : ℝ := cv d p.down

theorem c_pos (p : PP.{u}) : 0 < c d p := by
  rcases p with ⟨p⟩; fin_cases p <;> simp [c, cv]; linarith [d.2.1]

theorem supp_ne (p : PP.{u}) : (Finset.univ.filter fun i => p ∈ A i).Nonempty := by
  rcases p with ⟨p⟩
  fin_cases p
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨0, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩
  · exact ⟨1, by rw [Finset.mem_filter]; simp [A, q0, p1, p2, f1, f2]⟩

noncomputable def I0 (d : D) : Instance 7 PP.{u} where
  budget := 28
  approvals := A
  cost := c d
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := c_pos
  support_nonempty := supp_ne

theorem I0_app : (I0.{u} d).approvals = A := rfl
theorem I0_cost : (I0.{u} d).cost = c d := rfl
theorem I0_budget : (I0.{u} d).budget = 28 := rfl

theorem cq0 : c d q0.{u} = 5 / 2 := by simp [c, cv, q0]
theorem cp1 : c d p1.{u} = 3 := by simp [c, cv, p1]
theorem cp2 : c d p2.{u} = 3 := by simp [c, cv, p2]
theorem cf1 : c d f1.{u} = 6 := by simp [c, cv, f1]
theorem cf2 : c d f2.{u} = d.1 := by simp [c, cv, f2]

theorem ne_list : q0.{u} ≠ p1 ∧ q0.{u} ≠ p2 ∧ q0.{u} ≠ f1 ∧ q0.{u} ≠ f2 ∧ p1.{u} ≠ p2 ∧
    p1.{u} ≠ f1 ∧ p1.{u} ≠ f2 ∧ p2.{u} ≠ f1 ∧ p2.{u} ≠ f2 ∧ f1.{u} ≠ f2 := by
  simp [q0, p1, p2, f1, f2]

theorem supp_q0 : supporters (I0.{u} d) q0 = {0} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_p1 : supporters (I0.{u} d) p1 = {0, 1, 2, 3} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_p2 : supporters (I0.{u} d) p2 = {0, 1, 2, 3} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_f1 : supporters (I0.{u} d) f1 = {0, 4, 5, 6} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem supp_f2 : supporters (I0.{u} d) f2 = {1, 2, 3} := by
  ext i; rw [supporters, Finset.mem_filter, I0_app]
  fin_cases i <;> simp [A, q0, p1, p2, f1, f2]

theorem cases_PP (p : PP.{u}) : p = q0 ∨ p = p1 ∨ p = p2 ∨ p = f1 ∨ p = f2 := by
  rcases p with ⟨p⟩; fin_cases p <;> simp [q0, p1, p2, f1, f2]

def pre : Finset PP.{u} := {q0}
def fin3 : Finset PP.{u} := insert f2 (insert f1 {q0})

theorem costSet_pre : costSet (I0.{u} d) pre = 5 / 2 := by
  simp [costSet, pre, I0_cost, cq0]

theorem costSet_fin3 : costSet (I0.{u} d) fin3 = 17 / 2 + d.1 := by
  have h := ne_list.{u}
  rw [costSet, fin3, Finset.sum_insert (by simp [h.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.symm]),
    Finset.sum_insert (by simp [h.2.2.1.symm]), Finset.sum_singleton]
  simp [I0_cost, cq0, cf1, cf2]; norm_num; ring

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

theorem GR_val : GR (I0.{u} d) (5 / 2) ∅ = pre := by
  unfold GR
  rw [if_pos (by rw [Finset.empty_union]; exact (costSet_pre).le)]
  rfl

theorem MR_val : MR (I0.{u} d) 28 pre = fin3 := by
  have hu : pre.{u} ∪ {f1, f2} = fin3 := by
    ext x; simp [pre, fin3]; tauto
  unfold MR
  rw [hu, if_pos (by rw [costSet_fin3]; linarith [d.2.2])]

theorem mixed : IsMixedExecution (I0.{u} d) [GR, MR] [5 / 2, 28] ∅ fin3 := by
  refine ⟨rfl, ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro B hB; simp at hB; rcases hB with rfl | rfl <;> simp [I0_budget] <;> norm_num
  · simp; norm_num
  · intro R hR; simp at hR; rcases hR with rfl | rfl
    · exact GR_rule
    · exact MR_rule
  · intro B hB; simp at hB; subst hB; simp [costSet]; norm_num
  · exact MixedRun.cons _ _ _ _ _ _ _ GR_val.symm
      (MixedRun.cons _ _ _ _ _ _ _ MR_val.symm (MixedRun.nil _))

/-! ### Greedy -/

theorem greedy : IsGreedyOutcome (I0.{u} d) .standard (5 / 2) ∅ pre := by
  have hins : insert q0.{u} (∅ : Finset PP.{u}) = pre := by simp [pre]
  refine GreedyRun.step_standard _ _ q0 rfl ⟨⟨by simp, by simp [costSet, I0_cost, cq0]⟩, ?_⟩ ?_
  · intro q hq
    have h2 := hq.2
    simp only [costSet, Finset.sum_empty, zero_add, I0_cost] at h2
    rcases cases_PP q with rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    all_goals simp [cp1, cp2, cf1, cf2] at h2 <;> norm_num at h2
    linarith [d.2.1]
  · rw [hins]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    linarith [(I0 d).cost_pos p]

/-! ### Equal split, pre-allocation profile, minimum share -/

noncomputable def π0 (d : D) : Fin 7 → ℝ := equalSplitPayment (I0.{u} d) pre
noncomputable def b0 : Fin 7 → ℝ := ![3 / 2, 4, 4, 4, 4, 4, 4]

theorem π0_val : (π0.{u} d) = ![5 / 2, 0, 0, 0, 0, 0, 0] := by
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
    IsPreallocationProfile (I0.{u} d) pre ((28 - costSet (I0.{u} d) pre) / (I0.{u} d).budget) (π0 d) b0 := by
  rw [costSet_pre, I0_budget]
  refine ⟨by norm_num, ⟨fun i => by rw [π0_val]; fin_cases i <;> simp <;> norm_num, ?_⟩, ?_⟩
  · rw [costSet_pre, π0_val]; simp [Fin.sum_univ_succ]
  · apply rebalanced_of_const (I0 d) _ 4 (π0 d) b0
    · intro i; fin_cases i <;> simp [b0] <;> norm_num
    · simp [b0, Fin.sum_univ_succ, I0_budget]; norm_num
    · intro i; rw [π0_val]; fin_cases i <;> simp [b0] <;> norm_num

theorem minshare : IsMinimumVoterBudgetShare (I0.{u} d) (π0 d) b0 1 := by
  refine ⟨4, ⟨fun i => ?_, ⟨1, ?_⟩⟩, ?_⟩
  · rw [π0_val]; fin_cases i <;> simp [b0] <;> norm_num
  · rw [π0_val]; simp [b0]
  · rw [I0_budget]; norm_num

/-! ### MES -/

noncomputable def r1 : Fin 7 → ℝ := ![0, 4, 4, 4, 5 / 2, 5 / 2, 5 / 2]
noncomputable def r2 (d : D) : Fin 7 → ℝ :=
  ![0, 4 - d.1 / 3, 4 - d.1 / 3, 4 - d.1 / 3, 5 / 2, 5 / 2, 5 / 2]

noncomputable def s0 : MESState 7 PP.{u} := ⟨pre, b0⟩
noncomputable def s1 : MESState 7 PP.{u} := ⟨insert f1 pre, r1⟩
noncomputable def s2 (d : D) : MESState 7 PP.{u} := ⟨fin3, r2 d⟩

/-- Any MES rate of a project with at most `k` supporters is at least `1/k`. -/
theorem rate_ge_card (s : MESState 7 PP.{u}) (q : PP.{u}) (σ : ℝ)
    (h : MESRate (I0 d) (I0 d).cost s q σ) :
    1 ≤ ((supporters (I0 d) q).card : ℝ) * σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hle : ∑ i ∈ supporters (I0 d) q, min (s.remaining i) (σ * (I0 d).cost q) ≤
      ∑ _i ∈ supporters (I0 d) q, σ * (I0 d).cost q :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hc := (I0 d).cost_pos q
  nlinarith

theorem rate_ge_quarter (s : MESState 7 PP.{u}) (q : PP.{u}) (hq : q ≠ q0) (σ : ℝ)
    (h : MESRate (I0 d) (I0 d).cost s q σ) : 1 / 4 ≤ σ := by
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

theorem rate_f1 : MESRate (I0.{u} d) (I0 d).cost s0 f1 (1 / 4) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_f1, I0_cost, cf1]
  simp [s0, b0, Finset.sum_insert]; norm_num

theorem select1 : MESSelects (I0.{u} d) (I0 d).cost s0 f1 (1 / 4) := by
  refine ⟨⟨by simp [s0, pre, ne_list.2.2.1.symm], ?_⟩,
    ⟨rate_f1, fun σ hσ => rate_ge_quarter s0 f1 (ne_list.2.2.1.symm) σ hσ⟩, ?_⟩
  · unfold SupporterFunds; rw [supp_f1, I0_cost, cf1]
    simp [s0, b0, Finset.sum_insert]; norm_num
  · intro q σ hq hσ
    have hq0 : q ≠ q0 := by
      rintro rfl; exact hq.1 (by simp [s0, pre])
    exact rate_ge_quarter s0 q hq0 σ hσ.1

theorem next1 : s1.{u} = mesNext (I0 d) (I0 d).cost s0 f1 (1 / 4) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq, true_and]
  funext i
  rw [supp_f1, I0_cost, cf1]
  fin_cases i <;> simp [r1, b0] <;> norm_num

theorem rate_ge_third (q : PP.{u}) (hq : q = p1 ∨ q = p2 ∨ q = f2) (σ : ℝ)
    (h : MESRate (I0 d) (I0 d).cost s1 q σ) : 1 / 3 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hc := (I0 d).cost_pos q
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
    rw [min_eq_right (by nlinarith [d.2.2] : σ * d.1 ≤ 4)] at hsum
    nlinarith [d.2.1]

theorem rate_f2 : MESRate (I0.{u} d) (I0 d).cost s1 f2 (1 / 3) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_f2, I0_cost, cf2]
  simp [s1, r1, Finset.sum_insert]
  rw [min_eq_right (by linarith [d.2.2])]
  ring

theorem select2 : MESSelects (I0.{u} d) (I0 d).cost s1 f2 (1 / 3) := by
  have hne := ne_list.{u}
  refine ⟨⟨by simp [s1, pre, hne.2.2.2.2.2.2.2.2.2.symm, hne.2.2.2.1.symm], ?_⟩,
    ⟨rate_f2, fun σ hσ => rate_ge_third f2 (by simp) σ hσ⟩, ?_⟩
  · unfold SupporterFunds; rw [supp_f2, I0_cost, cf2]
    simp [s1, r1, Finset.sum_insert]; linarith [d.2.2]
  · intro q σ hq hσ
    have hq' : q = p1 ∨ q = p2 ∨ q = f2 := by
      have h1 := hq.1
      simp only [s1, pre, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases cases_PP q with rfl | rfl | rfl | rfl | rfl <;> simp_all
    exact rate_ge_third q hq' σ hσ.1

theorem next2 : (s2.{u} d) = mesNext (I0 d) (I0 d).cost s1 f2 (1 / 3) := by
  simp only [s2, mesNext, s1, MESState.mk.injEq]
  refine ⟨by simp [fin3, pre], ?_⟩
  funext i
  rw [supp_f2, I0_cost, cf2]
  fin_cases i <;> simp [r1, r2] <;> (try rw [min_eq_right (by linarith [d.2.2])]) <;> ring

theorem terminal : MESTerminal (I0.{u} d) (s2 d) := by
  intro p hp
  have hp' : p = p1 ∨ p = p2 := by
    simp only [s2, fin3, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases cases_PP p with rfl | rfl | rfl | rfl | rfl <;> simp_all
  unfold SupporterFunds
  rcases hp' with rfl | rfl
  · rw [supp_p1, I0_cost, cp1]; simp [s2, r2, Finset.sum_insert]; linarith [d.2.1]
  · rw [supp_p2, I0_cost, cp2]; simp [s2, r2, Finset.sum_insert]; linarith [d.2.1]

theorem mes : IsCostMESOutcome (I0.{u} d) pre b0 fin3 :=
  ⟨(s2 d), MESRun.step s0 s1 (s2 d) f1 (1 / 4) select1 next1
    (MESRun.step s1 (s2 d) (s2 d) f2 (1 / 3) select2 next2 (MESRun.refl _)), terminal, rfl⟩

/-! ### The EJR+ up to 2 violation -/

theorem not_ejr (θ : ℝ) (hθ : d.1 + 6 ≤ 16 * θ) : ¬ EJRPlusK (I0.{u} d) (θ * 1) 2 fin3 := by
  intro h
  have hne := ne_list.{u}
  have hQ : ({p1, p2} : Finset PP.{u}) ⊆ commonApproved (I0 d) {0, 1, 2, 3} \ fin3 := by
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
  have hQc : costSet (I0.{u} d) {p1, p2} = 6 := by
    simp [costSet, hne, I0_cost, cp1, cp2]; norm_num
  have hsat : costSatisfaction (I0.{u} d) i fin3 ≤ d.1 := by
    unfold costSatisfaction
    rw [I0_app]
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl
    · have : fin3.{u} ∩ A 0 = {f1, q0} := by
        ext x; rcases cases_PP x with rfl | rfl | rfl | rfl | rfl <;>
          simp [fin3, A, q0, p1, p2, f1, f2]
      rw [this, costSet, Finset.sum_insert (by simp [q0, f1]), Finset.sum_singleton, I0_cost,
        cf1, cq0]; linarith [d.2.1]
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
  rw [hQc, I0_budget] at hlt
  have hc : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
  rw [hc] at hlt
  norm_num at hlt
  linarith

end T3P

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 15 / 16 < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
      (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
      (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
        (B_G :: B_MES :: laterBudgets) ∅ final)
      (hgreedyRule : GreedyR I B_G ∅ = pre)
      (hgreedy : IsGreedyOutcome I .standard B_G ∅ pre)
      (hmesRule : MESR I B_MES pre = mesOut)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre
        ((B_MES - costSet I pre) / I.budget) π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b mesOut),
      EJRPlusK I (θ * αE) 2 final) := by
  intro h
  have h1 : 9 < min 10 (16 * θ - 6) := lt_min (by norm_num) (by linarith)
  have h2 : min 10 (16 * θ - 6) ≤ 10 := min_le_left _ _
  let d : MixedPB.T3P.D := ⟨min 10 (16 * θ - 6), h1, h2⟩
  have hd : d.1 + 6 ≤ 16 * θ := by
    have := min_le_right (10 : ℝ) (16 * θ - 6)
    show min 10 (16 * θ - 6) + 6 ≤ 16 * θ
    linarith
  exact MixedPB.T3P.not_ejr (d := d) θ hd
    (h (MixedPB.T3P.I0 d) MixedPB.T3P.GR MixedPB.T3P.MR [] (5 / 2) 28 [] MixedPB.T3P.pre
      MixedPB.T3P.fin3 MixedPB.T3P.fin3 (MixedPB.T3P.π0 d) MixedPB.T3P.b0 1
      MixedPB.T3P.mixed MixedPB.T3P.GR_val MixedPB.T3P.greedy MixedPB.T3P.MR_val rfl
      MixedPB.T3P.profile MixedPB.T3P.minshare MixedPB.T3P.mes)
