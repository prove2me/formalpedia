-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P14.spir_capacity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:34:15.457917+00:00
-- url     : https://prove2.me/submissions/1d93e164-e532-4fb2-8763-8987f0d41f49

import Theorems.hex_90.hex_f7.Thm_QAlgorithms_Papers_Independent_Next46_P14_spir_capacityRegion
import Mathlib
/-
QAlgorithms.Papers.Independent.Next46.P14.spir_capacity (8742aaaf-c696-4508-8779-4678ad196eba)
Reduction using QAlgorithms.Papers.Independent.Next46.P14.spir_capacityRegion.
With all multipliers one, the largest multiplier is one. In the feasible branch the diagonal of the closed rate rectangle is exactly the interval [0,1−1/N]. In the infeasible branch it is the singleton {0}. Bound every term of the extended supremum by the corresponding endpoint and witness equality with the constant vector at that endpoint.
-/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter QAlgorithms.Papers.Independent.Next46.P14
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (m : SpirParameters) (hK : 2 ≤ m.K) (hN : 2 ≤ m.N)
    (hequal : ∀ k, m.ell k = 1) (rho : ℝ) (hrho : 0 ≤ rho) :
    spirCapacity m rho = ENNReal.ofReal
      (if 1 / ((m.N : ℝ) - 1) ≤ rho then 1 - 1 / (m.N : ℝ) else 0) := by
  let j : Fin m.K := ⟨0, m.K_pos⟩
  have hmax : largestMultiplier m = 1 := by
    apply le_antisymm
    · exact Finset.sup_le (fun i _ => le_of_eq (hequal i))
    · exact (hequal j).symm.le.trans (Finset.le_sup (f := m.ell) (Finset.mem_univ j))
  let r : ℝ := if 1 / ((m.N : ℝ) - 1) ≤ rho then 1 - 1 / (m.N : ℝ) else 0
  have hn : (2 : ℝ) ≤ m.N := by exact_mod_cast hN
  have hr : 0 ≤ r := by
    unfold r
    split
    · exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (m.N : ℝ))).mpr (by linarith))
    · exact le_rfl
  have diag (t : ℝ) (ht : 0 ≤ t) :
      (fun _ : Fin m.K => t) ∈ spirCapacityRegion m rho ↔ t ≤ r := by
    rw [spir_capacityRegion m hK hN rho hrho]
    unfold r
    split
    · simp only [Set.mem_ofPred_eq, hequal, hmax, Nat.cast_one, div_one, one_mul]
      exact ⟨fun h => (h j).2, fun h _ => ⟨ht, h⟩⟩
    · rw [Set.mem_singleton_iff]
      exact ⟨fun h => (congrFun h j).le, fun h => funext fun _ => le_antisymm h ht⟩
  unfold spirCapacity
  apply le_antisymm
  · exact iSup_le fun t => ENNReal.ofReal_le_ofReal ((diag t.val t.property.1).mp t.property.2)
  · exact le_iSup (fun t : {t : ℝ // 0 ≤ t ∧ (fun _ : Fin m.K => t) ∈ spirCapacityRegion m rho} =>
      ENNReal.ofReal t.val) ⟨r, hr, (diag r hr).mpr le_rfl⟩

end
