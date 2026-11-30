-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_face_last_eq_boundary_subdiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:54.929267+00:00
-- url     : https://prove2.me/submissions/71b3365f-515e-4e35-87ba-85b0271663c6

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Theorems.hex_d9.hex_94.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdiv_face_last_eq_boundary_subdiv_of_faceData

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
    (x : Delta (n + 1)) (y : Delta n)
    (hxlast : x ⟨n + 1, by omega⟩ = 0)
    (hy : ∀ k : Fin (n + 1), y k = x (Fin.castSucc k)) :
    affineSubdivMap (n + 1) π x
      = stdSimplex.map (S := ℝ) ι (affineSubdivMap n ρ y) :=
  affineSubdiv_face_last_eq_boundary_subdiv_of_faceData π ι ρ hιρ x y hxlast hy
end SphereOddDegree.AffineBarycentricSubdivision
