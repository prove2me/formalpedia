-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_eq_of_zero_coord_and_prefixBarycenter_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:50.967426+00:00
-- url     : https://prove2.me/submissions/d819a07b-7d1e-4a1c-8209-9f9dbd8dac30

import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply



set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {m : ℕ}
    (π π' : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) (x : Delta m)
    (hx : x i = 0)
    (hprefix : ∀ k : Fin (m + 1), k ≠ i →
      prefixBarycenter m π k = prefixBarycenter m π' k) :
    affineSubdivMap m π x = affineSubdivMap m π' x := by
  apply stdSimplex.ext
  funext j
  rw [affineSubdivMap_apply, affineSubdivMap_apply]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hki : k = i
  · subst k
    simp [hx]
  · rw [hprefix k hki]
end SphereOddDegree.AffineBarycentricSubdivision
