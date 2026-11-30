-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_castSucc_eq_map_of_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:57.14796+00:00
-- url     : https://prove2.me/submissions/ed98c1bf-6b76-4d8b-a144-2b7b8b8e2af3

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_e7.hex_7e.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_def
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply



set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2)))
    (ι : Fin (n + 1) → Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hιρ : ∀ t : Fin (n + 1), ι (ρ t) = π (Fin.castSucc t))
    (k : Fin (n + 1)) :
    prefixBarycenter (n + 1) π (Fin.castSucc k)
      = stdSimplex.map (S := ℝ) ι (prefixBarycenter n ρ k) := by
  have h_comp : prefixVertex (n + 1) π (Fin.castSucc k) = ι ∘ prefixVertex n ρ k := by
    ext ⟨i, hi_val⟩
    have hi : i < n + 1 := by
      have : i < k.val + 1 := by simpa using hi_val
      have := k.isLt
      omega
    have h1 : prefixVertex (n + 1) π (Fin.castSucc k) ⟨i, hi_val⟩ = π (Fin.castSucc ⟨i, hi⟩) := rfl
    have h2 : (ι ∘ prefixVertex n ρ k) ⟨i, hi_val⟩ = ι (ρ ⟨i, hi⟩) := rfl
    rw [h1, h2, ← hιρ ⟨i, hi⟩]
  rw [prefixBarycenter_def, h_comp, ← stdSimplex.map_comp_apply, prefixBarycenter_def]
end SphereOddDegree.AffineBarycentricSubdivision
