-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.delta0_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:44:50.185262+00:00
-- url     : https://prove2.me/submissions/6607255c-ba97-4e99-9ba6-2ec0f30c840b

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (a b : Delta 0) : a = b := by
  apply Subtype.ext; funext i
  have ha := a.2.2; have hb := b.2.2
  have hi : i = 0 := by omega
  subst hi; rw [Fin.sum_univ_one] at ha hb; rw [ha, hb]
end SphereOddDegree.AffineBarycentricSubdivision
