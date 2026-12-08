-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:51:13.9692+00:00
-- url     : https://prove2.me/submissions/b00bbe14-20eb-4b60-b256-7125ecde0258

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
theorem solution {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : singularSimplices X n) :
    singularSimplexAsContinuousMap Y n (pushSimplex f n σ)
      = (ConcreteCategory.hom f).comp (singularSimplexAsContinuousMap X n σ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold singularSimplexAsContinuousMap; try unfold pushSimplex; try unfold ConcreteCategory.hom; first | fun_prop | continuity | measurability | simp_all | aesop)
