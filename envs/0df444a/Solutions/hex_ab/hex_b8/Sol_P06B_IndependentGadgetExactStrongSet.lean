-- Prove2me | solution 1 for P06B_IndependentGadgetExactStrongSet
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T17:08:33.729423+00:00
-- url     : https://prove2.me/submissions/86debda3-898f-4911-8963-6ef9e2406424

import Definitions.hex_fd.hex_c5.Def_P06B_IndependentGadgets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace P06BFixed

def witnessSelected : Selected := fun v => v = 0 ∨ v = 1 ∨ v = 4

set_option maxRecDepth 2048 in
theorem witness_fixedStrong : fixedStrong witnessSelected := by
  intro ρ
  fin_cases ρ <;> decide

theorem witness_selectedSize : selectedSize witnessSelected = 3 := by
  decide

theorem familySize_upper (t : ℕ) :
    ∃ selected : Fin t → Selected,
      localFamilyStrong selected ∧ familySize selected = 3 * t := by
  refine ⟨fun _ => witnessSelected, ?_, ?_⟩
  · intro i
    exact witness_fixedStrong
  · simp [familySize, witness_selectedSize, Nat.mul_comm]

end P06BFixed

namespace P06BLower

open P06BFixed

set_option maxRecDepth 2048 in
/-- Any fixed strong set for the two-clause gadget must select at least 3
variables. The witnesses falsify every literal in one clause at a time;
strict raw restriction therefore leaves exactly the unselected literals. -/
theorem fixedStrong_size_lower (selected : Selected)
    (h : fixedStrong selected) : 3 ≤ selectedSize selected := by
  have hlocal : ∀ s : Selected,
      (residualWidth (rawRestrict s (fun _ => false) leftClause) ≤ 2 ∧
       residualWidth (rawRestrict s (fun v => v = 0) rightClause) ≤ 2) →
        3 ≤ selectedSize s := by
    decide
  exact hlocal selected ⟨(h (fun _ => false)).1, (h (fun v => v = 0)).2⟩

/-- Summing the per-gadget bound yields the blockwise lower bound for the
strict raw-restriction model. -/
theorem familySize_lower {t : ℕ} (selected : Fin t → Selected)
    (h : localFamilyStrong selected) : 3 * t ≤ familySize selected := by
  rw [familySize]
  calc
    3 * t = ∑ _i : Fin t, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin t, selectedSize (selected i) :=
      Finset.sum_le_sum (fun i _ => fixedStrong_size_lower (selected i) (h i))

theorem familySize_exact (t : ℕ) :
    (∃ selected : Fin t → Selected, localFamilyStrong selected ∧ familySize selected = 3 * t) ∧
    (∀ selected : Fin t → Selected, localFamilyStrong selected → 3 * t ≤ familySize selected) :=
  ⟨familySize_upper t, fun selected h => familySize_lower selected h⟩

#print axioms familySize_exact

#print axioms fixedStrong_size_lower
#print axioms familySize_lower

end P06BLower

theorem solution (t : ℕ) :
    (∃ selected : Fin t → P06BFixed.Selected,
      P06BFixed.localFamilyStrong selected ∧ P06BFixed.familySize selected = 3 * t) ∧
    (∀ selected : Fin t → P06BFixed.Selected,
      P06BFixed.localFamilyStrong selected → 3 * t ≤ P06BFixed.familySize selected) :=
  P06BLower.familySize_exact t
