-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.DualSec.restr_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:35.29135+00:00
-- url     : https://prove2.me/submissions/62def5f6-4bd8-4e07-ac55-d157d3afa9ac

import Mathlib
import Definitions.hex_9d.hex_1e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleSheaf
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory Opposite TensorProduct AlgebraicGeometry TopologicalSpace
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.DualSec
variable {P : PMod X}
theorem solution {U U' : X.Opens} (hU : U' ≤ U) (φ ψ : DualSec P U) :
    restr hU (φ + ψ) = restr hU φ + restr hU ψ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
