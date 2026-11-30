-- Prove2me | solution 1 for GroundTheory.Global.isogConst_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:36:38.343545+00:00
-- url     : https://prove2.me/submissions/dbb3e8a8-d9d5-4b82-8516-c8023dcb580b

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Theorems.hex_be.hex_39.Thm_GroundTheory_Global_algebraMap_isogConst
import Theorems.hex_c8.hex_20.Thm_GroundTheory_Global_isogCoeff_mulIsogeny


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
variable (E)
namespace GroundTheory.Global
theorem _root_.solution (n : ℤ) (hn : n ≠ 0) : isogConst (mulIsogeny E n hn) = n :=
  (algebraMap F E.toAffine.FunctionField).injective (by
    rw [algebraMap_isogConst, isogCoeff_mulIsogeny, map_intCast])
end GroundTheory.Global
