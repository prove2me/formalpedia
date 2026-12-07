-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.smulAbRingHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:43.317526+00:00
-- url     : https://prove2.me/submissions/bfffd220-35d1-4646-95d2-604bc5cba98c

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
variable {X : Scheme.{u}}
theorem solution (F : X.Modules) (r : Γ(X, ⊤)) :
    smulAbRingHom F r = (SheafOfModules.toSheaf X.ringCatSheaf).map (smulHom F r) := by 
  rfl
