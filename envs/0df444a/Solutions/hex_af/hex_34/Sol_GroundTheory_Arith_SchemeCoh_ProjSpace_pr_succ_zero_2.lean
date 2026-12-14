-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:37:27.218716+00:00
-- url     : https://prove2.me/submissions/1a36353c-5022-452b-8240-ef500cd0122e

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A]
variable {A}
theorem solution (k : ℕ) (n : Fin (k + 2) → ℕ) :
    pr A (k + 1) n 0 = pullback.fst (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pullback.fst; try unfold toSpecBase; try unfold mpStr; first | rfl | simp_all | ring | omega | grind | aesop)
