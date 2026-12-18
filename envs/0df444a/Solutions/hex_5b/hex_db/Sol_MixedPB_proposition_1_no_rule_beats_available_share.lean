-- Prove2me | solution 1 for MixedPB.proposition_1_no_rule_beats_available_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:10:13.87848+00:00
-- url     : https://prove2.me/submissions/42fd1a54-0f1f-46c3-a21d-fcbbd8bacd10

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

namespace MSProp1

noncomputable def c0 (α : ℝ) : ℝ := if α < 1 then 1 - α else 2

theorem c0_pos (α : ℝ) (hα0 : 0 ≤ α) : 0 < c0 α := by
  unfold c0; split_ifs with h <;> linarith

theorem c0_le (α : ℝ) (hα0 : 0 ≤ α) : c0 α ≤ 2 := by
  unfold c0; split_ifs with h <;> linarith

def A (K m : ℕ) (i : Fin (K + 1)) : Finset (Fin (m + 1)) :=
  if i = 0 then {0} else Finset.univ.erase 0

noncomputable def cst (α α' : ℝ) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  if j = 0 then c0 α else α' / m

/-- The instance of Table 1 (with every project approved by some voter). -/
noncomputable def inst (α α' : ℝ) (m K : ℕ) (hα0 : 0 ≤ α) (hα' : 0 < α') (hm : 0 < m)
    (hK : 0 < K) : Instance (K + 1) (Fin (m + 1)) where
  budget := 1
  approvals := A K m
  cost := cst α α' m
  n_pos := Nat.succ_pos _
  budget_pos := one_pos
  cost_pos := fun j => by
    unfold cst; split_ifs
    · exact c0_pos α hα0
    · have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
  support_nonempty := fun j => by
    by_cases hj : j = 0
    · exact ⟨0, by simp [A, hj]⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have : (⟨1, by omega⟩ : Fin (K + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Finset.mem_filter]
      simp [A, this, hj]

section

variable {α α' : ℝ} {m K : ℕ} {hα0 : 0 ≤ α} {hα' : 0 < α'} {hm : 0 < m} {hK : 0 < K}

theorem cost_erase (X : Finset (Fin (m + 1))) :
    costSet (inst α α' m K hα0 hα' hm hK) (X.erase 0) = (X.erase 0).card * (α' / m) := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => α' / m), Finset.sum_const, nsmul_eq_mul]
  intro j hj
  show cst α α' m j = α' / m
  simp [cst, Finset.ne_of_mem_erase hj]

theorem cost_formula (X : Finset (Fin (m + 1))) :
    costSet (inst α α' m K hα0 hα' hm hK) X =
      (if (0 : Fin (m + 1)) ∈ X then c0 α else 0) + (X.erase 0).card * (α' / m) := by
  rw [← cost_erase]
  by_cases h0 : (0 : Fin (m + 1)) ∈ X
  · rw [if_pos h0]
    unfold costSet
    rw [← Finset.add_sum_erase X _ h0]
    rfl
  · rw [if_neg h0, zero_add, Finset.erase_eq_of_notMem h0]

theorem sat_zero (X : Finset (Fin (m + 1))) :
    costSatisfaction (inst α α' m K hα0 hα' hm hK) 0 X =
      (if (0 : Fin (m + 1)) ∈ X then c0 α else 0) := by
  unfold costSatisfaction
  have : X ∩ (inst α α' m K hα0 hα' hm hK).approvals 0 = if (0 : Fin (m + 1)) ∈ X then {0} else ∅ := by
    show X ∩ A K m 0 = _
    simp only [A, if_true]
    split_ifs with h
    · exact Finset.inter_singleton_of_mem h
    · exact Finset.inter_singleton_of_notMem h
  rw [this, cost_formula]
  split_ifs <;> simp_all

theorem sat_succ (X : Finset (Fin (m + 1))) (i : Fin (K + 1)) (hi : i ≠ 0) :
    costSatisfaction (inst α α' m K hα0 hα' hm hK) i X = (X.erase 0).card * (α' / m) := by
  unfold costSatisfaction
  have : X ∩ (inst α α' m K hα0 hα' hm hK).approvals i = X.erase 0 := by
    show X ∩ A K m i = _
    simp only [A, if_neg hi]
    ext x; simp [and_comm]
  rw [this, cost_erase]

theorem welfare_formula (X : Finset (Fin (m + 1))) :
    welfare (inst α α' m K hα0 hα' hm hK) X =
      (if (0 : Fin (m + 1)) ∈ X then c0 α else 0) + K * ((X.erase 0).card * (α' / m)) := by
  unfold welfare
  rw [Fin.sum_univ_succ, sat_zero]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => sat_succ X i.succ (Fin.succ_ne_zero i)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

theorem solution_core (α α' : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hgt : α < α')
    (R : ∀ (n m : ℕ), VotingRule n (Fin m))
    (hR : ∀ n m, IsVotingRule (R n m)) :
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      AdmissibleRuleInput I I.budget P₀ ∧
      AvailableShare I I.budget P₀ α ∧
      ¬ EfficientUpToOne I (α' * I.budget) (R n m I I.budget P₀)) ∧
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      AdmissibleRuleInput I I.budget P₀ ∧
      AvailableShare I I.budget P₀ α ∧
      ¬ EJRPlus I α' (R n m I I.budget P₀)) := by
  have hα' : 0 < α' := by linarith
  -- parameters
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = Nat.ceil (α' / (α' - α)) + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : α' / (α' - α) < m := by
    have := Nat.le_ceil (α' / (α' - α))
    rw [hmdef]; push_cast; linarith
  have hmα : α * m < (m - 1) * α' := by
    have hd : 0 < α' - α := by linarith
    rw [div_lt_iff₀ hd] at hm1
    nlinarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = Nat.ceil (2 * m / α') + m + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : 2 * m / α' < K := by
    have := Nat.le_ceil (2 * m / α')
    rw [hKdef]; push_cast; linarith
  have hKa : 2 < K * (α' / m) := by
    rw [div_lt_iff₀ hα'] at hK2
    rw [mul_div_assoc', lt_div_iff₀ hmR]; linarith
  have hKm : (m : ℝ) ≤ K + 1 := by
    have : m ≤ K + 1 := by omega
    exact_mod_cast this
  set I := inst α α' m K hα0 hα' hm hK with hIdef
  have hIB : I.budget = 1 := rfl
  -- the pre-selected set
  set P₀ : Finset (Fin (m + 1)) := if α < 1 then {0} else ∅ with hP0def
  have hcP0 : costSet I P₀ = 1 - α := by
    rw [hP0def]
    split_ifs with h
    · rw [cost_formula]; simp [c0, h]
    · rw [cost_formula]; simp; linarith
  have hadm : AdmissibleRuleInput I I.budget P₀ := ⟨one_pos, le_rfl, by rw [hcP0, hIB]; linarith⟩
  have hshare : AvailableShare I I.budget P₀ α := by
    unfold AvailableShare; rw [hcP0, hIB]; ring
  set S := R (K + 1) (m + 1) I I.budget P₀ with hSdef
  have hP0S : P₀ ⊆ S := (hR (K + 1) (m + 1) I I.budget P₀ hadm).1
  have hcS : costSet I S ≤ 1 := (hR (K + 1) (m + 1) I I.budget P₀ hadm).2.trans_eq hIB
  rw [cost_formula] at hcS
  set j := (S.erase 0).card with hjdef
  have hαm : (0 : ℝ) ≤ α' / m := div_nonneg hα'.le hmR.le
  have hjnn : (0 : ℝ) ≤ j * (α' / m) := mul_nonneg (Nat.cast_nonneg _) hαm
  -- voter 0's satisfaction is at most 1 - α, and the other projects cost at most α
  have hsat0 : (if (0 : Fin (m + 1)) ∈ S then c0 α else 0) ≤ 1 - α ∧ j * (α' / m) ≤ α := by
    by_cases h : α < 1
    · have h0 : (0 : Fin (m + 1)) ∈ S := hP0S (by simp [hP0def, h])
      rw [if_pos h0] at hcS ⊢
      have : c0 α = 1 - α := by simp [c0, h]
      rw [this] at hcS ⊢
      exact ⟨le_rfl, by linarith⟩
    · have hα1' : α = 1 := le_antisymm hα1 (not_lt.1 h)
      have h0 : (0 : Fin (m + 1)) ∉ S := by
        intro h0
        rw [if_pos h0] at hcS
        have : c0 α = 2 := by simp [c0, h]
        linarith
      rw [if_neg h0] at hcS ⊢
      exact ⟨by linarith, by linarith⟩
  obtain ⟨hs0, hjα⟩ := hsat0
  have hjm : (j : ℝ) + 1 < m := by
    rw [mul_div_assoc', div_le_iff₀ hmR] at hjα
    by_contra hcon; push_neg at hcon
    nlinarith
  have hjm' : j + 1 < m := by exact_mod_cast hjm
  -- an unselected cheap project
  obtain ⟨p, hp, hpS⟩ : ∃ p ∈ (Finset.univ.erase (0 : Fin (m + 1))), p ∉ S.erase 0 := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hp0 : p ≠ 0 := Finset.ne_of_mem_erase hp
  have hpS' : p ∉ S := fun h => hpS (Finset.mem_erase.2 ⟨hp0, h⟩)
  have hcp : I.cost p = α' / m := by show cst α α' m p = _; simp [cst, hp0]
  have hjm1 : (j : ℝ) + 1 ≤ m - 1 := by
    have : j + 2 ≤ m := by omega
    have : ((j + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    push_cast at this; linarith
  refine ⟨⟨K + 1, m + 1, I, P₀, hadm, hshare, ?_⟩, ⟨K + 1, m + 1, I, P₀, hadm, hshare, ?_⟩⟩
  · -- efficiency
    intro heff
    set Q : Finset (Fin (m + 1)) := Finset.univ.erase 0 with hQdef
    have hQcard : (Q.erase 0).card = m := by
      rw [hQdef, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
    have hQfeas : FeasibleAt I (α' * I.budget) Q := by
      unfold FeasibleAt
      rw [cost_formula, hQcard, hIB]
      simp [hQdef]; field_simp; rfl
    have hwQ : welfare I Q = K * α' := by
      have hQ0 : (0 : Fin (m + 1)) ∉ Q := by simp [hQdef]
      rw [welfare_formula, hQcard, if_neg hQ0]; field_simp; ring
    rcases heff with h | ⟨q, hq, h⟩
    · have := h Q hQfeas
      rw [hwQ, welfare_formula] at this
      have hj2 : (j : ℝ) + 2 ≤ m := by
        have : j + 2 ≤ m := by omega
        exact_mod_cast this
      have : (K : ℝ) * α' ≤ 1 - α + K * ((m - 2) * (α' / m)) := by
        have h1 : (j : ℝ) * (α' / m) ≤ (m - 2) * (α' / m) :=
          mul_le_mul_of_nonneg_right (by linarith) hαm
        nlinarith
      have e : (K : ℝ) * ((m - 2) * (α' / m)) = K * α' - 2 * (K * (α' / m)) := by
        field_simp <;> ring
      nlinarith
    · have := h Q hQfeas
      rw [hwQ, welfare_formula] at this
      have hcard : (((insert q S).erase 0).card : ℝ) ≤ j + 1 := by
        have hsub : (insert q S).erase 0 ⊆ insert q (S.erase 0) := by
          intro x hx
          rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase hx) with rfl | h
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hx, h⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        exact_mod_cast this
      have hite : (if (0 : Fin (m + 1)) ∈ insert q S then c0 α else 0) ≤ 2 := by
        split_ifs
        · exact c0_le α hα0
        · norm_num
      have h1 : (((insert q S).erase 0).card : ℝ) * (α' / m) ≤ (m - 1) * (α' / m) :=
        mul_le_mul_of_nonneg_right (by linarith) hαm
      have e : (K : ℝ) * ((m - 1) * (α' / m)) = K * α' - K * (α' / m) := by
        field_simp <;> ring
      nlinarith
  · -- EJR+
    intro hejr
    set N' : Finset (Fin (K + 1)) := Finset.univ.erase 0 with hN'
    have hN'card : N'.card = K := by
      rw [hN', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hne : N'.Nonempty := by
      rw [← Finset.card_pos, hN'card]; exact hK
    have hpc : p ∈ commonApproved I N' \ S := by
      rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i hi => ?_⟩, hpS'⟩
      show p ∈ A K m i
      simp [A, Finset.ne_of_mem_erase hi, hp0]
    obtain ⟨i, hi, hlt⟩ := hejr N' hne p hpc
    rw [sat_succ S i (Finset.ne_of_mem_erase hi), hcp, hN'card, hIB] at hlt
    have h1 : (j : ℝ) * (α' / m) + α' / m ≤ (m - 1) * (α' / m) := by
      have := mul_le_mul_of_nonneg_right hjm1 hαm
      linarith
    have h2 : (m - 1) * (α' / m) ≤ α' * K * 1 / ((K + 1 : ℕ) : ℝ) := by
      push_cast
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < K + 1)]
      field_simp
      nlinarith
    have : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    linarith

end MSProp1

end MixedPB

open MixedPB in
theorem solution
    (α α' : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hgt : α < α')
    (R : ∀ (n m : ℕ), VotingRule n (Fin m))
    (hR : ∀ n m, IsVotingRule (R n m)) :
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      AdmissibleRuleInput I I.budget P₀ ∧
      AvailableShare I I.budget P₀ α ∧
      ¬ EfficientUpToOne I (α' * I.budget) (R n m I I.budget P₀)) ∧
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      AdmissibleRuleInput I I.budget P₀ ∧
      AvailableShare I I.budget P₀ α ∧
      ¬ EJRPlus I α' (R n m I I.budget P₀)) :=
  MSProp1.solution_core α α' hα0 hα1 hgt R hR
