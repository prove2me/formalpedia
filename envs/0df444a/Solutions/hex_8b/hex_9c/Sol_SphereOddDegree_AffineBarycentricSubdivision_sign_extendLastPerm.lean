-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:02.679172+00:00
-- url     : https://prove2.me/submissions/07212661-eb42-42f9-9505-ecd1c4c22822

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished

set_option autoImplicit true
open scoped BigOperators
open Equiv Equiv.Perm
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {n : ℕ}
    (ρ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign (extendLastPerm ρ) = Equiv.Perm.sign ρ := by
  classical
  unfold extendLastPerm
  exact Equiv.Perm.viaFintypeEmbedding_sign ρ (Fin.castSuccOrderEmb.toEmbedding)
end SphereOddDegree.AffineBarycentricSubdivision
