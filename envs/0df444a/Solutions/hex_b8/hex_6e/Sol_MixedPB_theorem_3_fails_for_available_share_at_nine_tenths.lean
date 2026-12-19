-- Prove2me | solution 1 for MixedPB.theorem_3_fails_for_available_share_at_nine_tenths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:51.517903+00:00
-- url     : https://prove2.me/submissions/fa631bb3-068a-4260-b5cc-f63dc46fcf93

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

namespace MixedPB

namespace T3A

/-! Projects (`Fin 5`): `0 = p₁` (cost 1), `1 = p₂` (cost 1), `2 = F` (cost 101/25),
`3 = q` (cost 99/100), `4 = E` (cost 501/100).
Voters (`Fin 107`): `0 = j`, `1,2,3 = a`, `4,5,6` approve only `F`, the rest approve nothing. -/

def A (i : Fin 107) : Finset (Fin 5) :=
  if i.val = 0 then {0, 1, 2, 3}
  else if i.val < 4 then {0, 1, 4}
  else if i.val < 7 then {2}
  else ∅

noncomputable def c : Fin 5 → ℝ := ![1, 1, 101 / 25, 99 / 100, 501 / 100]

theorem c_pos (p : Fin 5) : 0 < c p := by
  fin_cases p <;> simp [c]

theorem supp_ne (p : Fin 5) : (Finset.univ.filter fun i => p ∈ A i).Nonempty := by
  fin_cases p
  · exact ⟨0, by simp [A]⟩
  · exact ⟨0, by simp [A]⟩
  · exact ⟨0, by simp [A]⟩
  · exact ⟨0, by simp [A]⟩
  · exact ⟨1, by simp [A]⟩

noncomputable def I0 : Instance 107 (Fin 5) where
  budget := 214
  approvals := A
  cost := c
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := c_pos
  support_nonempty := supp_ne

theorem I0_app : I0.approvals = A := rfl
theorem I0_cost : I0.cost = c := rfl
theorem I0_budget : I0.budget = 214 := rfl

theorem supp_0 : supporters I0 0 = {0, 1, 2, 3} := by
  rw [supporters, I0_app]; decide
theorem supp_1 : supporters I0 1 = {0, 1, 2, 3} := by
  rw [supporters, I0_app]; decide
theorem supp_2 : supporters I0 2 = {0, 4, 5, 6} := by
  rw [supporters, I0_app]; decide
theorem supp_3 : supporters I0 3 = {0} := by
  rw [supporters, I0_app]; decide
theorem supp_4 : supporters I0 4 = {1, 2, 3} := by
  rw [supporters, I0_app]; decide

def pre : Finset (Fin 5) := {2, 3}
def fin3 : Finset (Fin 5) := {2, 3, 4}

theorem costSet_pre : costSet I0 pre = 503 / 100 := by
  simp [costSet, pre, I0_cost, c]; norm_num

theorem costSet_fin3 : costSet I0 fin3 = 1004 / 100 := by
  simp [costSet, fin3, I0_cost, c]; norm_num

/-! ### The two voting rules -/

open Classical in
noncomputable def GR : VotingRule 107 (Fin 5) := fun I B S =>
  if costSet I (S ∪ pre) ≤ B then S ∪ pre else S

open Classical in
noncomputable def MR : VotingRule 107 (Fin 5) := fun I B S =>
  if costSet I (S ∪ {4}) ≤ B then S ∪ {4} else S

theorem GR_rule : IsVotingRule GR := by
  intro I B S h
  unfold GR
  split_ifs with hc
  · exact ⟨Finset.subset_union_left, hc⟩
  · exact ⟨le_rfl, h.2.2⟩

theorem MR_rule : IsVotingRule MR := by
  intro I B S h
  unfold MR
  split_ifs with hc
  · exact ⟨Finset.subset_union_left, hc⟩
  · exact ⟨le_rfl, h.2.2⟩

theorem GR_val : GR I0 (503 / 100) ∅ = pre := by
  unfold GR
  rw [if_pos (by rw [Finset.empty_union]; exact (costSet_pre).le)]
  rfl

theorem MR_val : MR I0 214 pre = fin3 := by
  have hu : pre ∪ {4} = fin3 := by decide
  unfold MR
  rw [hu, if_pos (by rw [costSet_fin3]; norm_num)]

theorem mixed : IsMixedExecution I0 [GR, MR] [503 / 100, 214] ∅ fin3 := by
  refine ⟨rfl, ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro B hB; simp at hB; rcases hB with rfl | rfl <;> simp [I0_budget] <;> norm_num
  · simp; norm_num
  · intro R hR; simp at hR; rcases hR with rfl | rfl
    · exact GR_rule
    · exact MR_rule
  · intro B hB; simp at hB; subst hB; simp [costSet]; norm_num
  · exact MixedRun.cons _ _ _ _ _ _ _ GR_val.symm
      (MixedRun.cons _ _ _ _ _ _ _ MR_val.symm (MixedRun.nil _))

/-! ### Greedy: picks `F` (support 4, ties with `p₁, p₂` broken towards the larger
project) and then the low-support project `q`. -/

theorem supp_card_le (p : Fin 5) : (supporters I0 p).card ≤ 4 := by
  rw [supporters, I0_app]; revert p; decide

theorem greedy : IsGreedyOutcome I0 .standard (503 / 100) ∅ pre := by
  have h1 : insert (2 : Fin 5) (∅ : Finset (Fin 5)) = {2} := by decide
  have h2 : insert (3 : Fin 5) ({2} : Finset (Fin 5)) = pre := by decide
  refine GreedyRun.step_standard _ _ 2 rfl ⟨⟨by simp, by simp [costSet, I0_cost, c]; norm_num⟩,
    fun q _ => by rw [supp_2]; exact supp_card_le q⟩ ?_
  rw [h1]
  refine GreedyRun.step_standard _ _ 3 rfl ⟨⟨by decide, by simp [costSet, I0_cost, c]; norm_num⟩,
    fun q hq => ?_⟩ ?_
  · have hq2 := hq.2
    have hq1 := hq.1
    fin_cases q
    · simp [costSet, I0_cost, c] at hq2; norm_num at hq2
    · simp [costSet, I0_cost, c] at hq2; norm_num at hq2
    · exact absurd (by simp) hq1
    · exact le_rfl
    · simp [costSet, I0_cost, c] at hq2; norm_num at hq2
  · rw [h2]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    linarith [I0.cost_pos p]

/-! ### Equal-Split payments and the rebalanced profile (water level `L = 2`). -/

noncomputable def π0 : Fin 107 → ℝ := equalSplitPayment I0 pre

noncomputable def g (k : ℕ) : ℝ :=
  if k = 0 then 0 else if 4 ≤ k ∧ k < 7 then 99 / 100 else 2

noncomputable def b0 (i : Fin 107) : ℝ := g i.val

theorem pre_inter (i : Fin 107) : pre ∩ A i =
    if i.val = 0 then {2, 3} else if 4 ≤ i.val ∧ i.val < 7 then {2} else ∅ := by
  unfold A pre
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]; decide
  · by_cases h4 : i.val < 4
    · have h4' : ¬ (4 ≤ i.val) := by omega
      simp only [h0, h4, h4', if_false, if_true, false_and]; decide
    · by_cases h7 : i.val < 7
      · have h4' : 4 ≤ i.val := by omega
        simp only [h0, h4, h7, h4', if_false, if_true, and_self]; decide
      · simp only [h0, h4, h7, if_false, and_false]; decide

theorem π0_val (i : Fin 107) : π0 i =
    if i.val = 0 then 2 else if 4 ≤ i.val ∧ i.val < 7 then 101 / 100 else 0 := by
  unfold π0 equalSplitPayment
  rw [I0_app, pre_inter]
  by_cases h0 : i.val = 0
  · simp only [h0, if_true]
    rw [Finset.sum_pair (by decide), supp_2, supp_3, I0_cost]
    simp [c]; norm_num
  · by_cases h7 : 4 ≤ i.val ∧ i.val < 7
    · rw [if_neg h0, if_pos h7, if_neg h0, if_pos h7, Finset.sum_singleton, supp_2, I0_cost]
      simp [c]; norm_num
    · simp only [h0, h7, if_false, Finset.sum_empty]

theorem b0_eq (i : Fin 107) : b0 i = max 0 (2 - π0 i) := by
  rw [π0_val, b0, g]
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h7 : 4 ≤ i.val ∧ i.val < 7
    · simp only [h0, h7, if_false, if_true]; norm_num
    · simp only [h0, h7, if_false]; norm_num

theorem sum_b0 : ∑ i, b0 i = 20897 / 100 := by
  unfold b0
  rw [Fin.sum_univ_eq_sum_range g 107]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g]
  norm_num

theorem sum_π0 : ∑ i, π0 i = 503 / 100 := by
  have : ∀ i : Fin 107, π0 i = (fun k : ℕ =>
      if k = 0 then (2 : ℝ) else if 4 ≤ k ∧ k < 7 then 101 / 100 else 0) i.val := by
    intro i; rw [π0_val]
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      if k = 0 then (2 : ℝ) else if 4 ≤ k ∧ k < 7 then 101 / 100 else 0) 107]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

noncomputable def αA : ℝ := (214 - costSet I0 pre) / I0.budget

theorem αA_val : αA = 20897 / 21400 := by
  rw [αA, costSet_pre, I0_budget]; norm_num

theorem water : IsRebalanced I0 αA π0 b0 ∧ IsMinimumEndowment π0 b0 2 := by
  apply rebalancing_water_filling_is_optimal I0 αA π0 b0 2 b0_eq
  · rw [sum_b0, αA_val, I0_budget]; norm_num
  · exact ⟨1, by rw [π0_val]; norm_num⟩

theorem profile : IsPreallocationProfile I0 pre αA π0 b0 := by
  refine ⟨by rw [αA_val]; norm_num, ⟨fun i => ?_, ?_⟩, water.1⟩
  · rw [π0_val]; split_ifs <;> norm_num
  · rw [sum_π0, costSet_pre]

theorem minshare : IsMinimumVoterBudgetShare I0 π0 b0 1 :=
  ⟨2, water.2, by rw [I0_budget]; norm_num⟩

/-! ### MES: buys `E` at rate `1/3` (tied with `p₁, p₂`), after which `p₁, p₂` are
unaffordable. -/

noncomputable def r1 (i : Fin 107) : ℝ := if 1 ≤ i.val ∧ i.val < 4 then 33 / 100 else b0 i

noncomputable def s0 : MESState 107 (Fin 5) := ⟨pre, b0⟩
noncomputable def s1 : MESState 107 (Fin 5) := ⟨fin3, r1⟩

theorem b0_a (i : Fin 107) (h : 1 ≤ i.val ∧ i.val < 4) : b0 i = 2 := by
  rw [b0, g, if_neg (by omega), if_neg (by omega)]

theorem b0_0 : b0 0 = 0 := by simp [b0, g]

theorem rate_ge_card (s : MESState 107 (Fin 5)) (q : Fin 5) (σ : ℝ)
    (h : MESRate I0 I0.cost s q σ) :
    1 ≤ ((supporters I0 q).card : ℝ) * σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hle : ∑ i ∈ supporters I0 q, min (s.remaining i) (σ * I0.cost q) ≤
      ∑ _i ∈ supporters I0 q, σ * I0.cost q :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  have hc := I0.cost_pos q
  nlinarith

theorem rate_p (q : Fin 5) (hq : q = 0 ∨ q = 1) (σ : ℝ) (h : MESRate I0 I0.cost s0 q σ) :
    1 / 3 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  by_contra hlt; push Not at hlt
  have hcq : I0.cost q = 1 := by rcases hq with rfl | rfl <;> simp [I0_cost, c]
  have hs : supporters I0 q = {0, 1, 2, 3} := by rcases hq with rfl | rfl; exact supp_0; exact supp_1
  rw [hs, hcq] at hsum
  simp only [s0] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, b0_0, b0_a 1 (by decide), b0_a 2 (by decide), b0_a 3 (by decide)] at hsum
  rw [min_eq_left (by linarith : (0:ℝ) ≤ σ * 1), min_eq_right (by linarith : σ * 1 ≤ 2)] at hsum
  linarith

theorem rate_E : MESRate I0 I0.cost s0 4 (1 / 3) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_4]
  simp only [s0]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    b0_a 1 (by decide), b0_a 2 (by decide), b0_a 3 (by decide)]
  simp [I0_cost, c]; norm_num

theorem select1 : MESSelects I0 I0.cost s0 4 (1 / 3) := by
  refine ⟨⟨by simp [s0, pre], ?_⟩, ⟨rate_E, fun σ hσ => ?_⟩, ?_⟩
  · unfold SupporterFunds; rw [supp_4]; simp only [s0]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      b0_a 1 (by decide), b0_a 2 (by decide), b0_a 3 (by decide)]
    simp [I0_cost, c]; norm_num
  · have := rate_ge_card s0 4 σ hσ
    rw [supp_4] at this; simp at this; linarith
  · intro q σ hq hσ
    have hq1 := hq.1
    simp only [s0, pre] at hq1
    fin_cases q
    · exact rate_p 0 (Or.inl rfl) σ hσ.1
    · exact rate_p 1 (Or.inr rfl) σ hσ.1
    · exact absurd (by decide) hq1
    · exact absurd (by decide) hq1
    · have := rate_ge_card s0 4 σ hσ.1
      rw [supp_4] at this; simp at this; linarith

theorem next1 : s1 = mesNext I0 I0.cost s0 4 (1 / 3) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨by decide, ?_⟩
  funext i
  rw [supp_4]
  by_cases ha : 1 ≤ i.val ∧ i.val < 4
  · have hmem : i ∈ ({1, 2, 3} : Finset (Fin 107)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      simp only [Fin.val_one, Fin.isValue]
      omega
    rw [if_pos hmem, r1, if_pos ha, b0_a i ha]
    simp [I0_cost, c]; norm_num
  · have hmem : i ∉ ({1, 2, 3} : Finset (Fin 107)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      simp only [Fin.val_one, Fin.isValue]
      omega
    rw [if_neg hmem, r1, if_neg ha]

theorem terminal : MESTerminal I0 s1 := by
  intro p hp
  have hp' : p = 0 ∨ p = 1 := by
    simp only [s1, fin3] at hp
    fin_cases p <;> simp_all
  have hr0 : r1 0 = 0 := by simp [r1, b0, g]
  have hra : ∀ i : Fin 107, 1 ≤ i.val ∧ i.val < 4 → r1 i = 33 / 100 := fun i h => by
    rw [r1, if_pos h]
  unfold SupporterFunds
  have hs : supporters I0 p = {0, 1, 2, 3} := by rcases hp' with rfl | rfl; exact supp_0; exact supp_1
  have hcp : I0.cost p = 1 := by rcases hp' with rfl | rfl <;> simp [I0_cost, c]
  rw [hs, hcp]
  simp only [s1]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hr0, hra 1 (by decide), hra 2 (by decide), hra 3 (by decide)]
  norm_num

theorem mes : IsCostMESOutcome I0 pre b0 fin3 :=
  ⟨s1, MESRun.step s0 s1 s1 4 (1 / 3) select1 next1 (MESRun.refl _), terminal, rfl⟩

/-! ### The violation of EJR+ up to two projects. -/

theorem not_ejr (γ : ℝ) (hγ : 703 / 800 ≤ γ) : ¬ EJRPlusK I0 γ 2 fin3 := by
  intro h
  have hQ : ({0, 1} : Finset (Fin 5)) ⊆ commonApproved I0 {0, 1, 2, 3} \ fin3 := by
    intro x hx
    rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter, I0_app]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide
    · rcases hx with rfl | rfl <;> decide
  obtain ⟨i, hi, hlt⟩ := h {0, 1, 2, 3} ⟨0, by simp⟩ {0, 1} hQ (by decide)
  have hQc : costSet I0 {0, 1} = 2 := by
    simp [costSet, I0_cost, c]; norm_num
  have hsat : costSatisfaction I0 i fin3 ≤ 503 / 100 := by
    unfold costSatisfaction
    rw [I0_app]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · have : fin3 ∩ A 0 = {2, 3} := by decide
      rw [this]; exact le_of_eq costSet_pre
    · have : fin3 ∩ A 1 = {4} := by decide
      rw [this]; simp [costSet, I0_cost, c]; norm_num
    · have : fin3 ∩ A 2 = {4} := by decide
      rw [this]; simp [costSet, I0_cost, c]; norm_num
    · have : fin3 ∩ A 3 = {4} := by decide
      rw [this]; simp [costSet, I0_cost, c]; norm_num
  rw [hQc, I0_budget] at hlt
  have hc : ({0, 1, 2, 3} : Finset (Fin 107)).card = 4 := by decide
  rw [hc] at hlt
  norm_num at hlt
  linarith

end T3A

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 9 / 10 ≤ θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
      (pre mesOut final : Finset P) (π b : Fin n → ℝ)
      (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
        (B_G :: B_MES :: laterBudgets) ∅ final)
      (hgreedyRule : GreedyR I B_G ∅ = pre)
      (hgreedy : IsGreedyOutcome I .standard B_G ∅ pre)
      (hmesRule : MESR I B_MES pre = mesOut)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre
        ((B_MES - costSet I pre) / I.budget) π b)
      (hmes : IsCostMESOutcome I pre b mesOut),
      EJRPlusK I (θ * ((B_MES - costSet I pre) / I.budget)) 2 final) := by
  intro h
  have hv := h T3A.I0 T3A.GR T3A.MR [] (503 / 100) 214 [] T3A.pre T3A.fin3 T3A.fin3 T3A.π0 T3A.b0
    T3A.mixed T3A.GR_val T3A.greedy T3A.MR_val rfl T3A.profile T3A.mes
  have hα : (214 - costSet T3A.I0 T3A.pre) / T3A.I0.budget = 20897 / 21400 := T3A.αA_val
  rw [hα] at hv
  exact T3A.not_ejr _ (by nlinarith) hv
