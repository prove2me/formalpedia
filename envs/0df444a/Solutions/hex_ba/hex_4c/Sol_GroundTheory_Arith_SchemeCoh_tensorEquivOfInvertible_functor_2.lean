-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.tensorEquivOfInvertible_functor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:46.048521+00:00
-- url     : https://prove2.me/submissions/8db6f3eb-9f47-4422-94a4-69fda3910e6a

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}
theorem solution (hL : IsInvertibleSheaf L) :
    (tensorEquivOfInvertible hL).functor = tensorRight L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
