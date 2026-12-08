-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.H.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:54:26.460898+00:00
-- url     : https://prove2.me/submissions/067b8cb2-c31f-4424-ae73-516668268455

import Mathlib
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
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
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Limits
universe w' w v u
variable {X : Scheme.{u}} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
theorem solution (F : X.Modules) (n : ℕ) (a : A) (x : Sheaf.H.{w'} (modulesAb F) n) :
    a • x = Sheaf.H.map.{w'} (modulesAbMap
      (smulHom F (algebraMap A Γ(X, ⊤) a))) n x := by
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
  | (try unfold Sheaf.H.map; try unfold modulesAbMap; try unfold smulHom; first | rfl | simp_all | ring | omega | grind | aesop)
