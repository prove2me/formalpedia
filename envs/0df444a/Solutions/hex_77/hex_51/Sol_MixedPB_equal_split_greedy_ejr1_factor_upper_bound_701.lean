-- Prove2me | solution 1 for MixedPB.equal_split_greedy_ejr1_factor_upper_bound_701
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:57:51.895282+00:00
-- url     : https://prove2.me/submissions/f15857ed-8207-47ab-84c6-6f91847c69b4

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace E1S

/-! Voters `Fin 17`: `J = [0,3)` (zero MES budget), outsiders `O = [3,10)`, members
`M = [10,17)`.  Projects `Fin 6`: `0 = F` (cost 701, approved by `J ∪ O`), `1 = q` (cost 690,
approved by `J`), `2 = E` (cost 1400, approved by `M`), `3,4,5` small (cost 701, approved by
`J ∪ M`). -/

def appr (i : Fin 17) : Finset (Fin 6) :=
  Finset.univ.filter fun p =>
    (i.val < 3 ∧ p.val ≠ 2) ∨ (3 ≤ i.val ∧ i.val < 10 ∧ p.val = 0) ∨ (10 ≤ i.val ∧ 2 ≤ p.val)

def cst (p : Fin 6) : ℝ :=
  if p.val = 0 then 701 else if p.val = 1 then 690 else if p.val = 2 then 1400 else 701

def bud : ℝ := 51003 / 10

def I : Instance 17 (Fin 6) where
  budget := bud
  approvals := appr
  cost := cst
  n_pos := by norm_num
  budget_pos := by unfold bud; norm_num
  cost_pos := fun p => by unfold cst; split_ifs <;> norm_num
  support_nonempty := fun p => by
    by_cases h : p.val = 2
    · exact ⟨⟨10, by omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by omega⟩, by simp [appr]; omega⟩

theorem mem_appr (i : Fin 17) (p : Fin 6) :
    p ∈ I.approvals i ↔
      ((i.val < 3 ∧ p.val ≠ 2) ∨ (3 ≤ i.val ∧ i.val < 10 ∧ p.val = 0) ∨
        (10 ≤ i.val ∧ 2 ≤ p.val)) := by
  simp [I, appr]

theorem mem_supp (p : Fin 6) (i : Fin 17) :
    i ∈ supporters I p ↔
      ((i.val < 3 ∧ p.val ≠ 2) ∨ (3 ≤ i.val ∧ i.val < 10 ∧ p.val = 0) ∨
        (10 ≤ i.val ∧ 2 ≤ p.val)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr i p

def Jset : Finset (Fin 17) := Finset.univ.filter fun i => i.val < 3
def Mset : Finset (Fin 17) := Finset.univ.filter fun i => 10 ≤ i.val
def Gset : Finset (Fin 17) := Finset.univ.filter fun i => i.val < 10
def Hset : Finset (Fin 17) := Finset.univ.filter fun i => i.val < 3 ∨ 10 ≤ i.val

def pre : Finset (Fin 6) := {0, 1}
def fin3 : Finset (Fin 6) := {0, 1, 2}
def Tset : Finset (Fin 6) := {3, 4, 5}

theorem supp_F : supporters I 0 = Gset := by
  ext i; rw [mem_supp]; simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (0 : Fin 6).val = 0 := rfl
  rw [this]; omega
theorem supp_q : supporters I 1 = Jset := by
  ext i; rw [mem_supp]; simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (1 : Fin 6).val = 1 := rfl
  rw [this]; omega
theorem supp_E : supporters I 2 = Mset := by
  ext i; rw [mem_supp]; simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (2 : Fin 6).val = 2 := rfl
  rw [this]; omega
theorem supp_p (p : Fin 6) (hp : 3 ≤ p.val) : supporters I p = Hset := by
  ext i; rw [mem_supp]; simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem card_G : Gset.card = 10 := by decide
theorem card_J : Jset.card = 3 := by decide
theorem card_M : Mset.card = 7 := by decide
theorem card_H : Hset.card = 10 := by decide

theorem cost_eq (p : Fin 6) : I.cost p = cst p := rfl
theorem cF : I.cost 0 = 701 := by simp [cost_eq, cst]
theorem cq : I.cost 1 = 690 := by simp [cost_eq, cst]
theorem cE : I.cost 2 = 1400 := by
  rw [cost_eq, cst]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
theorem cP (p : Fin 6) (hp : 3 ≤ p.val) : I.cost p = 701 := by
  simp only [cost_eq, cst]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem cost_cases (p : Fin 6) : p = 0 ∨ p = 1 ∨ p = 2 ∨ 3 ≤ p.val := by
  rcases p with ⟨v, hv⟩
  interval_cases v <;> simp [Fin.ext_iff]

theorem card_supp_le (p : Fin 6) : (supporters I p).card ≤ 10 := by
  rcases cost_cases p with rfl | rfl | rfl | hp
  · rw [supp_F, card_G]
  · rw [supp_q, card_J]; norm_num
  · rw [supp_E, card_M]; norm_num
  · rw [supp_p p hp, card_H]

theorem costSet_pre : costSet I pre = 1391 := by
  simp only [costSet, pre]
  rw [Finset.sum_pair (by decide), cF, cq]; norm_num

/-! ### Greedy (standard): `F` (tied with the small projects at support 10), then `q`. -/

theorem greedy : IsGreedyOutcome I .standard 1391 ∅ pre := by
  refine GreedyRun.step_standard _ _ 0 rfl
    ⟨⟨Finset.notMem_empty _, by simp [costSet, cF]; norm_num⟩,
      fun q _ => by rw [supp_F, card_G]; exact card_supp_le q⟩ ?_
  have hS : insert (0 : Fin 6) (∅ : Finset (Fin 6)) = {0} := by simp
  rw [hS]
  refine GreedyRun.step_standard _ _ 1 rfl
    ⟨⟨by decide, by simp [costSet, cF, cq]; norm_num⟩, fun q hq => ?_⟩ ?_
  · obtain ⟨hq1, hq2⟩ := hq
    simp only [costSet, Finset.sum_singleton, cF] at hq2
    rcases cost_cases q with rfl | rfl | rfl | hp
    · exact absurd (Finset.mem_singleton_self _) hq1
    · exact le_rfl
    · rw [cE] at hq2; norm_num at hq2
    · rw [cP q hp] at hq2; norm_num at hq2
  · have h1 : insert (1 : Fin 6) {0} = pre := by decide
    rw [h1]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    have := I.cost_pos p
    linarith

/-! ### Equal-Split payments. -/

def πv (i : Fin 17) : ℝ := if i.val < 3 then 3001 / 10 else if i.val < 10 then 701 / 10 else 0

theorem es_val : equalSplitPayment I pre = πv := by
  funext i
  unfold equalSplitPayment πv
  by_cases h1 : i.val < 3
  · have : pre ∩ I.approvals i = pre := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩; rcases h with rfl | rfl <;> simp <;> omega
    rw [this, if_pos h1, pre, Finset.sum_pair (by decide), supp_F, card_G, supp_q, card_J, cF, cq]
    norm_num
  by_cases h2 : i.val < 10
  · have : pre ∩ I.approvals i = {0} := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      constructor
      · rintro ⟨h | h, _⟩
        · exact h
        · subst h; omega
      · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; simp; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_singleton, supp_F, card_G, cF]
    norm_num
  · have : pre ∩ I.approvals i = ∅ := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rw [mem_appr]
      rintro (rfl | rfl) <;> simp <;> omega
    rw [this, if_neg h1, if_neg h2, Finset.sum_empty]

/-! ### Rebalancing to water level `300`. -/

def bv (i : Fin 17) : ℝ := if i.val < 3 then 0 else if i.val < 10 then 2299 / 10 else 300

def αA : ℝ := (37093 / 10) / bud
def αE : ℝ := 300 * 17 / bud

theorem sum_bv : ∑ i, bv i = 37093 / 10 := by
  simp [bv, Fin.sum_univ_succ]; norm_num

theorem sum_πv : ∑ i, πv i = 1391 := by
  simp [πv, Fin.sum_univ_succ]; norm_num

theorem water : IsRebalanced I αA (equalSplitPayment I pre) bv ∧
    IsMinimumEndowment (equalSplitPayment I pre) bv 300 := by
  apply rebalancing_water_filling_is_optimal
  · intro i
    rw [es_val]
    unfold bv πv
    split_ifs <;> norm_num
  · rw [sum_bv, αA]; show (37093 / 10 : ℝ) = 37093 / 10 / bud * bud
    rw [div_mul_cancel₀]; unfold bud; norm_num
  · exact ⟨⟨10, by omega⟩, by rw [es_val]; simp [πv]⟩

theorem profile : IsPreallocationProfile I pre αA (equalSplitPayment I pre) bv := by
  refine ⟨by unfold αA bud; norm_num, ⟨fun i => ?_, ?_⟩, water.1⟩
  · rw [es_val]; unfold πv; split_ifs <;> norm_num
  · rw [es_val, sum_πv, costSet_pre]

theorem minshare : IsMinimumVoterBudgetShare I (equalSplitPayment I pre) bv αE :=
  ⟨_, water.2, by unfold αE; rfl⟩

/-! ### MES: buys `E` at rate `1/7` (tied with the small projects), then stops. -/

theorem bv_M (i : Fin 17) (hi : i ∈ Mset) : bv i = 300 := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_neg (by omega)]

def s0 : MESState 17 (Fin 6) := ⟨pre, bv⟩

def r1 (i : Fin 17) : ℝ := if i.val < 3 then 0 else if i.val < 10 then 2299 / 10 else 100

def s1 : MESState 17 (Fin 6) := ⟨fin3, r1⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset, c = 7 * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]; norm_num

theorem rate_E : MESRate I I.cost s0 2 (1 / 7) := by
  refine ⟨by norm_num, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => (200 : ℝ)) (fun i hi => by
    rw [bv_M i hi, cE]; norm_num), sum_M_const, cE]; norm_num

theorem rate_E_ge (σ : ℝ) (h : MESRate I I.cost s0 2 σ) : 1 / 7 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset, min (s0.remaining i) (σ * I.cost 2) ≤ ∑ _i ∈ Mset, σ * I.cost 2 :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const, cE] at hle
  linarith

theorem H_eq : Hset = Jset ∪ Mset := by
  ext i; simp only [Hset, Jset, Mset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]

theorem JM_disj : Disjoint Jset Mset := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [Jset, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

theorem rate_p_ge (p : Fin 6) (hp : 3 ≤ p.val) (σ : ℝ) (h : MESRate I I.cost s0 p σ) :
    1 / 7 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p p hp, H_eq, Finset.sum_union JM_disj, cP p hp] at hsum
  have h0 : ∑ i ∈ Jset, min (s0.remaining i) (σ * 701) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [s0, bv, if_pos hi]
    exact min_le_left _ _
  have hle : ∑ i ∈ Mset, min (s0.remaining i) (σ * 701) ≤ ∑ _i ∈ Mset, σ * 701 :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  linarith

theorem funds_E : SupporterFunds I s0 2 = 2100 := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => (300 : ℝ)) (fun i hi => bv_M i hi), sum_M_const]
  norm_num

theorem select1 : MESSelects I I.cost s0 2 (1 / 7) := by
  refine ⟨⟨by decide, by rw [funds_E, cE]; norm_num⟩, ⟨rate_E, fun σ h => rate_E_ge σ h⟩,
    fun q σ hq hσ => ?_⟩
  have hq1 := hq.1
  simp only [s0] at hq1
  rcases cost_cases q with rfl | rfl | rfl | hp
  · exact absurd (by decide) hq1
  · exact absurd (by decide) hq1
  · exact rate_E_ge σ hσ.1
  · exact rate_p_ge q hp σ hσ.1

theorem next1 : s1 = mesNext I I.cost s0 2 (1 / 7) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨by decide, ?_⟩
  funext i
  rw [supp_E]
  by_cases hi : i ∈ Mset
  · rw [if_pos hi, bv_M i hi, cE]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; rw [if_neg (by omega), if_neg (by omega)]; norm_num
  · rw [if_neg hi]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    unfold r1 bv
    split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal I s1 := by
  intro p hp
  have hp3 : 3 ≤ p.val := by
    simp only [s1, fin3] at hp
    rcases cost_cases p with rfl | rfl | rfl | h
    · exact absurd (by decide) hp
    · exact absurd (by decide) hp
    · exact absurd (by decide) hp
    · exact h
  unfold SupporterFunds
  rw [supp_p p hp3, cP p hp3, H_eq, Finset.sum_union JM_disj]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [r1, if_pos hi]),
    Finset.sum_congr rfl (g := fun _ => (100 : ℝ)) (fun i hi => by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [r1]; rw [if_neg (by omega), if_neg (by omega)]), sum_M_const]
  norm_num

theorem mes : IsCostMESOutcome I pre bv fin3 :=
  ⟨s1, MESRun.step s0 s1 s1 2 _ select1 next1 (MESRun.refl _), terminal, rfl⟩

/-! ### The violation: `N' = J ∪ M`, `T = {3,4,5}`. -/

theorem costT : costSet I Tset = 2103 := by
  simp only [costSet, Tset]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), cP 3 (by decide),
    cP 4 (by decide), cP 5 (by decide)]
  norm_num

theorem hT : Tset ⊆ commonApproved I Hset := by
  intro p hp
  have hp3 : 3 ≤ p.val := by
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  rw [commonApproved, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [mem_appr]; omega

theorem sat_H (i : Fin 17) (hi : i ∈ Hset) : costSatisfaction I i fin3 ≤ 1400 := by
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < 3
  · have : fin3 ∩ I.approvals i = pre := by
      ext p; simp only [Finset.mem_inter, pre, fin3, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      rcases cost_cases p with rfl | rfl | rfl | hp
      · simp; omega
      · simp; omega
      · simp; try omega
      · constructor
        · rintro ⟨h, _⟩; rcases h with rfl | rfl | rfl <;> simp at hp
        · rintro (rfl | rfl) <;> simp at hp
    rw [this, costSet_pre]; norm_num
  · have : fin3 ∩ I.approvals i = {2} := by
      ext p; simp only [Finset.mem_inter, fin3, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      rcases cost_cases p with rfl | rfl | rfl | hp
      · simp; omega
      · simp; omega
      · simp; omega
      · constructor
        · rintro ⟨h, _⟩; rcases h with rfl | rfl | rfl <;> simp at hp
        · rintro rfl; simp at hp
    rw [this, costSet, Finset.sum_singleton, cE]

theorem violation (θ : ℝ) (hθ : 701 / 1000 ≤ θ) : ¬ EJR1 I (αE * θ) fin3 := by
  intro h
  have hcoh : IsCohesive I (αE * θ) Hset Tset := by
    refine ⟨⟨0, by simp [Hset]⟩, hT, ?_⟩
    rw [costT, card_H]
    have : αE * θ * ((10 : ℕ) : ℝ) * I.budget / ((17 : ℕ) : ℝ) = 3000 * θ := by
      show 300 * 17 / bud * θ * ((10 : ℕ) : ℝ) * bud / ((17 : ℕ) : ℝ) = 3000 * θ
      have : bud ≠ 0 := by unfold bud; norm_num
      field_simp; norm_num
    rw [this]; linarith
  rcases h _ _ hcoh with h1 | ⟨i, hi, p, hp, hlt⟩
  · have : (3 : Fin 6) ∈ fin3 := h1 (by decide)
    exact absurd this (by decide)
  · rw [Finset.mem_sdiff] at hp
    have hp3 : 3 ≤ p.val := by
      rcases cost_cases p with rfl | rfl | rfl | h
      · exact absurd (by decide) hp.2
      · exact absurd (by decide) hp.2
      · exact absurd (by decide) hp.2
      · exact h
    rw [costT, cP p hp3] at hlt
    have := sat_H i hi
    linarith

end E1S

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : 701 / 1000 ≤ θ) :
    ¬ ∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ),
      IsGreedyOutcome I .standard B_G ∅ pre →
      IsEqualSplitPayment I pre π →
      IsPreallocationProfile I pre α π b →
      IsMinimumVoterBudgetShare I π b αE →
      IsCostMESOutcome I pre b Pstar →
      EJR1 I (αE * θ) Pstar := by
  intro h
  exact E1S.violation θ hθ (h E1S.I 1391 E1S.pre E1S.fin3 E1S.αA E1S.αE
    (equalSplitPayment E1S.I E1S.pre) E1S.bv E1S.greedy rfl E1S.profile E1S.minshare E1S.mes)
