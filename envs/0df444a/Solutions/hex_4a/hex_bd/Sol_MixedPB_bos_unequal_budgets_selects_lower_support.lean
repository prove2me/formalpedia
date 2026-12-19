-- Prove2me | solution 1 for MixedPB.bos_unequal_budgets_selects_lower_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:01:11.09661+00:00
-- url     : https://prove2.me/submissions/cb1899db-b36e-4999-9bbe-82e65d841045

import Theorems.hex_88.hex_24.Thm_MixedPB_bos_ratio_lower_bound_by_supporter_money

set_option autoImplicit false

namespace MixedPB
namespace BOSUnequal

/-- Voter 0 approves project 0; voters 1, 2 approve project 1; unit costs; budget 2. -/
noncomputable def inst : Instance 3 (Fin 2) where
  budget := 2
  approvals := ![{0}, {1}, {1}]
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; norm_num
  support_nonempty := by intro p; fin_cases p <;> decide

noncomputable def bud : Fin 3 → ℝ := ![1, 1 / 10, 1 / 10]

lemma sup0 : supporters inst 0 = {0} := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {1, 2} := by simp only [supporters, inst]; decide

lemma aff (q : Fin 2) : AffordableAt inst 2 ∅ q := by
  refine ⟨by simp, ?_⟩
  simp [costSet, inst]

/-- Every certificate has ratio at least 1 for project 0 and at least 5/2 for project 1. -/
lemma lb (r : Fin 2) (α ρ : ℝ) (h : BOSAffordable inst bud r α ρ) :
    (r = 0 → 1 ≤ ρ / α) ∧ (r = 1 → 5 / 2 ≤ ρ / α) := by
  obtain ⟨-, -, hlb⟩ := bos_ratio_lower_bound_by_supporter_money inst bud r α ρ h
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · subst hr
    rw [sup0] at hlb
    simp [bud, inst] at hlb
    linarith
  · subst hr
    rw [sup1, Finset.sum_pair (by decide)] at hlb
    simp [bud, inst] at hlb
    norm_num at hlb
    linarith

lemma cert0 : BOSAffordable inst bud 0 1 1 := by
  refine ⟨one_pos, le_rfl, zero_le_one, ?_⟩
  rw [sup0]; simp [bud, inst]

end BOSUnequal
end MixedPB

open MixedPB MixedPB.BOSUnequal in
theorem solution :
    ∃ (I : Instance 3 (Fin 2)) (b : Fin 3 → ℝ) (p q : Fin 2),
      (∀ r, I.cost r = 1) ∧ (∀ i, 0 ≤ b i) ∧
      AffordableAt I I.budget ∅ p ∧ AffordableAt I I.budget ∅ q ∧
      (supporters I p).card < (supporters I q).card ∧
      (∃ α ρ, BOSAffordable I b p α ρ ∧
        ∀ r α' ρ', AffordableAt I I.budget ∅ r → BOSAffordable I b r α' ρ' → ρ / α ≤ ρ' / α') ∧
      ∀ p' α ρ, AffordableAt I I.budget ∅ p' → BOSAffordable I b p' α ρ →
        (∀ r α' ρ', AffordableAt I I.budget ∅ r → BOSAffordable I b r α' ρ' →
          ρ / α ≤ ρ' / α') → p' = p := by
  refine ⟨inst, bud, 0, 1, fun _ => rfl, ?_, aff 0, aff 1, ?_, ⟨1, 1, cert0, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [bud]
  · rw [sup0, sup1]; decide
  · intro r α' ρ' _ h
    rw [div_one]
    fin_cases r
    · exact (lb 0 α' ρ' h).1 rfl
    · linarith [(lb 1 α' ρ' h).2 rfl]
  · intro p' α ρ _ h hmin
    by_contra hne
    have hp' : p' = 1 := by fin_cases p' <;> simp_all
    subst hp'
    have h1 := (lb 1 α ρ h).2 rfl
    have h2 := hmin 0 1 1 (aff 0) cert0
    rw [div_one] at h2
    linarith
