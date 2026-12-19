-- Prove2me | solution 1 for MixedPB.greedy_first_choice_unaffordable_for_mes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:08:02.958881+00:00
-- url     : https://prove2.me/submissions/f190c822-8752-46e2-90b7-252982c4d236

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace GreedyVsMES

/-- Project 0 (cost 5/2) approved by voters 0, 1; project 1 (cost 1/2) by voter 2; budget 3. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0}, {0}, {1}]
  cost := ![5 / 2, 1 / 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = {0, 1} := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {2} := by simp only [supporters, inst]; decide
lemma c0 : inst.cost 0 = 5 / 2 := rfl
lemma c1 : inst.cost 1 = 1 / 2 := rfl

noncomputable def start : MESState 3 (Fin 2) := ⟨∅, fun _ => 1⟩

lemma not_purch0 : ¬ MESPurchasable inst start 0 := by
  rintro ⟨-, h⟩
  rw [SupporterFunds, sup0, Finset.sum_pair (by decide), c0] at h
  simp [start] at h; norm_num at h

lemma purch1 : MESPurchasable inst start 1 := by
  refine ⟨by simp [start], ?_⟩
  rw [SupporterFunds, sup1, c1]; simp [start]; norm_num

lemma least1 : IsLeastMESRate inst inst.cost start 1 1 := by
  refine ⟨⟨zero_le_one, ?_⟩, fun σ ⟨hσ, hsum⟩ => ?_⟩
  · rw [sup1, c1]; simp [start]; norm_num
  · rw [sup1, c1] at hsum
    simp [start] at hsum
    by_contra hlt; push Not at hlt
    have : min 1 (σ * (1 / 2)) < 1 / 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
    linarith

end GreedyVsMES
end MixedPB

open MixedPB MixedPB.GreedyVsMES in
theorem solution :
    ∃ (I : Instance 3 (Fin 2)) (a b : Fin 2), a ≠ b ∧
      -- standard Greedy's first choice is `a`, and it is the only possible one
      MaxSupportAffordable I I.budget ∅ a ∧
      (∀ r, MaxSupportAffordable I I.budget ∅ r → r = a) ∧
      -- MES from equal budgets B/n cannot buy `a` and selects `b`
      ¬ MESPurchasable I ⟨∅, fun _ => I.budget / 3⟩ a ∧
      (∃ ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ b ρ) ∧
      (∀ r ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ r ρ → r = b) := by
  have hst : (⟨∅, fun _ => inst.budget / 3⟩ : MESState 3 (Fin 2)) = start := by
    simp [start, inst]
  have haff : ∀ q, AffordableAt inst inst.budget ∅ q := by
    intro q; refine ⟨by simp, ?_⟩
    fin_cases q <;> simp [costSet, inst] <;> norm_num
  have hcard : (supporters inst 1).card < (supporters inst 0).card := by
    rw [sup0, sup1]; decide
  refine ⟨inst, 0, 1, by decide, ⟨haff 0, fun q _ => ?_⟩, fun r hr => ?_, ?_, ?_, ?_⟩
  · fin_cases q
    · exact le_rfl
    · exact hcard.le
  · by_contra hne
    have : r = 1 := by fin_cases r <;> simp_all
    subst this
    have := hr.2 0 (haff 0)
    omega
  · rw [hst]; exact not_purch0
  · rw [hst]
    refine ⟨1, purch1, least1, fun q σ hq hl => ?_⟩
    fin_cases q
    · exact absurd hq not_purch0
    · exact least1.2 σ hl.1
  · rw [hst]
    intro r ρ hsel
    by_contra hne
    have : r = 0 := by fin_cases r <;> simp_all
    subst this
    exact not_purch0 hsel.1
