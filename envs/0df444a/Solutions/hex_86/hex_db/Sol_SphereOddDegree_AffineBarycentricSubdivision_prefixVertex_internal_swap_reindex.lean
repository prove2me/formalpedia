-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.prefixVertex_internal_swap_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:50.488903+00:00
-- url     : https://prove2.me/submissions/c52584ee-88f5-4540-98f0-08f0d56512b8

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply



set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (k : Fin (n + 2)) (hk : k ≠ Fin.castSucc i) :
    ∃ e : Equiv.Perm (Fin (k.val + 1)),
      ∀ t : Fin (k.val + 1),
        prefixVertex (n + 1) π k t =
          prefixVertex (n + 1)
            ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) k (e t) := by
  classical
  rcases lt_trichotomy k.val i.val with ( hk_lt | hk_eq | hk_gt ) <;> simp_all +decide [ prefixVertex ];
  · refine' ⟨ Equiv.refl _, _ ⟩ ; simp +decide [ Equiv.swap_apply_def ];
    grind;
  · exact False.elim <| hk <| Fin.ext hk_eq;
  · use Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩;
    intro t; by_cases h : t.val = i.val <;> by_cases h' : t.val = i.val + 1 <;> simp_all +decide [ Fin.ext_iff, Equiv.swap_apply_def ] ;
end SphereOddDegree.AffineBarycentricSubdivision
