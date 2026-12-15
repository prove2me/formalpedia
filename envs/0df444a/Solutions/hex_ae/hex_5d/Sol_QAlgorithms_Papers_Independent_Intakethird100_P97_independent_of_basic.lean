-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P97.independent_of_basic
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:53:34.94714+00:00
-- url     : https://prove2.me/submissions/36936112-cbb4-4178-812b-91c1b6d02850

import Definitions.hex_8c.hex_95.Def_QAlgorithms_Papers_Independent_Intakethird100_P97

noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P97

namespace IndHelp
def L1 : List ℤ := [0, 3, 3, 4, 2, 3, 3, 4, 2, 3, 3, 4, 4, 3, 3, 2]
def L2 : List ℤ := [0, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 6, 5, 5, 2]

def BasicZ (r : Finset (Fin 4) → ℤ) : Prop :=
  r ∅ = 0 ∧ (∀ x, 0 ≤ r x) ∧
  (∀ x y : Finset (Fin 4), Disjoint x y → 0 ≤ r (x ∪ y) - r y + r x) ∧
  (∀ x y z : Finset (Fin 4), Disjoint x y → Disjoint x z → Disjoint y z →
    0 ≤ (r (z ∪ x) - r x) + (r (z ∪ y) - r y)) ∧
  (∀ x y : Finset (Fin 4), Disjoint x y → 0 ≤ r x + r y - r (x ∪ y)) ∧
  (∀ x z y : Finset (Fin 4), Disjoint x z → Disjoint x y → Disjoint z y →
    0 ≤ r (x ∪ y) + r (y ∪ z) - r (x ∪ y ∪ z) - r y)

instance (r : Finset (Fin 4) → ℤ) : Decidable (BasicZ r) := by unfold BasicZ; infer_instance

set_option maxRecDepth 100000 in
theorem basic1 : BasicZ (fun s => L1.getD (subsetMask s) 0) := by decide
set_option maxRecDepth 100000 in
theorem basic2 : BasicZ (fun s => L2.getD (subsetMask s) 0) := by decide



theorem mask_lt (s : Finset (Fin 4)) : subsetMask s < 16 := by
  revert s; decide

theorem rayOne_eq (s : Finset (Fin 4)) : rayOne s = ((L1.getD (subsetMask s) 0 : ℤ) : ℝ) := by
  have := mask_lt s
  unfold rayOne
  generalize subsetMask s = n at *
  interval_cases n <;> simp [L1]

theorem rayTwo_eq (s : Finset (Fin 4)) : rayTwo s = ((L2.getD (subsetMask s) 0 : ℤ) : ℝ) := by
  have := mask_lt s
  unfold rayTwo
  generalize subsetMask s = n at *
  interval_cases n <;> simp [L2]


theorem un (i1 i2 : DecidableEq (Fin 4)) (x y : Finset (Fin 4)) :
    @Union.union _ (@Finset.instUnion _ i1) x y = @Union.union _ (@Finset.instUnion _ i2) x y := by
  congr; exact Subsingleton.elim _ _

def CZ (r : Finset (Fin 4) → ℤ) : Prop :=
  r ({0} ∪ {1}) + r ({1} ∪ {2}) - r ({0} ∪ {1} ∪ {2}) - r {1} = 0 ∧
  r ({1} ∪ {0}) + r ({0} ∪ {2}) - r ({1} ∪ {0} ∪ {2}) - r {0} = 0 ∧
  r ({0} ∪ {3}) + r ({3} ∪ {1}) - r ({0} ∪ {3} ∪ {1}) - r {3} = 0 ∧
  r {2} + r {3} - r ({2} ∪ {3}) < r {2} + r ({0} ∪ {1}) - r ({2} ∪ ({0} ∪ {1}))

theorem cz1 : CZ (fun s => L1.getD (subsetMask s) 0) := by unfold CZ; decide
theorem cz2 : CZ (fun s => L2.getD (subsetMask s) 0) := by unfold CZ; decide

theorem cnn (t : ℝ) (ht : 0 < t) (z : ℤ) (hz : 0 ≤ z) : 0 ≤ t * (z : ℝ) :=
  mul_nonneg ht.le (by exact_mod_cast hz)

end IndHelp

namespace QAlgorithms.Papers.Independent.Intakethird100.P97
attribute [local instance] Classical.propDecidable Classical.decEq

theorem transfer (r : Finset (Fin 4) → ℤ) (hb : IndHelp.BasicZ r) (t : ℝ) (ht : 0 < t) :
    BasicInequalities (fun s => t * (r s : ℝ)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb
  refine ⟨by simp [h0], fun x => mul_nonneg ht.le (by exact_mod_cast h1 x), ?_, ?_, ?_, ?_⟩
  · intro x y hd
    have := h2 x y hd
    have := IndHelp.cnn t ht _ this
    simp only [entropyDifference]; push_cast at this; linarith
  · intro x y z hxy hxz hyz
    have := h3 x y z hxy hxz hyz
    have := IndHelp.cnn t ht _ this
    simp only [entropyDifference]; push_cast at this; linarith
  · intro x y hd
    have := h4 x y hd
    have := IndHelp.cnn t ht _ this
    simp only [mutualValue]; push_cast at this; linarith
  · intro x z y h1 h2 h3
    have := h5 x z y h1 h2 h3
    simp only [conditionalMutualValue]
    have := IndHelp.cnn t ht _ this
    push_cast at this; linarith


theorem transferC (r : Finset (Fin 4) → ℤ) (hb : IndHelp.CZ r) (t : ℝ) (ht : 0 < t) :
    Constraints (fun s => t * (r s : ℝ)) ∧
      mutualValue (fun s => t * (r s : ℝ)) ({2} : Finset (Fin 4)) ({3} : Finset (Fin 4)) <
        mutualValue (fun s => t * (r s : ℝ)) ({2} : Finset (Fin 4)) (({0} : Finset (Fin 4)) ∪ ({1} : Finset (Fin 4))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have h1' : ((r ({0} ∪ {1}) + r ({1} ∪ {2}) - r ({0} ∪ {1} ∪ {2}) - r {1} : ℤ) : ℝ) = 0 := by exact_mod_cast h1
  have h2' : ((r ({1} ∪ {0}) + r ({0} ∪ {2}) - r ({1} ∪ {0} ∪ {2}) - r {0} : ℤ) : ℝ) = 0 := by exact_mod_cast h2
  have h3' : ((r ({0} ∪ {3}) + r ({3} ∪ {1}) - r ({0} ∪ {3} ∪ {1}) - r {3} : ℤ) : ℝ) = 0 := by exact_mod_cast h3
  have h4' : ((r {2} + r {3} - r ({2} ∪ {3}) : ℤ) : ℝ) < ((r {2} + r ({0} ∪ {1}) - r ({2} ∪ ({0} ∪ {1})) : ℤ) : ℝ) := by exact_mod_cast h4
  push_cast at h1' h2' h3' h4'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [conditionalMutualValue]; linear_combination t * h1'
  · simp only [conditionalMutualValue]; linear_combination t * h2'
  · simp only [conditionalMutualValue]; linear_combination t * h3'
  · simp only [mutualValue]; nlinarith

end QAlgorithms.Papers.Independent.Intakethird100.P97

open QAlgorithms.Papers.Independent.Intakethird100.P97 in
attribute [local instance] Classical.propDecidable Classical.decEq in
theorem solution :
    ∀ h ∈ ({rayOne, rayTwo} : Set (Finset (Fin 4) → ℝ)), ∀ t : ℝ, 0 < t →
      BasicInequalities (fun s => t * h s) ∧ Constraints (fun s => t * h s) ∧
      mutualValue (fun s => t * h s) ({2} : Finset (Fin 4)) ({3} : Finset (Fin 4)) <
        mutualValue (fun s => t * h s) ({2} : Finset (Fin 4)) (({0} : Finset (Fin 4)) ∪ ({1} : Finset (Fin 4))) := by
  intro h hh t ht
  rcases hh with rfl | rfl
  · have he : (fun s => t * rayOne s) = fun s => t * ((IndHelp.L1.getD (subsetMask s) 0 : ℤ) : ℝ) := by
      funext s; rw [IndHelp.rayOne_eq]
    rw [he]
    exact ⟨transfer _ IndHelp.basic1 t ht, transferC _ IndHelp.cz1 t ht⟩
  · have he : (fun s => t * rayTwo s) = fun s => t * ((IndHelp.L2.getD (subsetMask s) 0 : ℤ) : ℝ) := by
      funext s; rw [IndHelp.rayTwo_eq]
    rw [he]
    exact ⟨transfer _ IndHelp.basic2 t ht, transferC _ IndHelp.cz2 t ht⟩
