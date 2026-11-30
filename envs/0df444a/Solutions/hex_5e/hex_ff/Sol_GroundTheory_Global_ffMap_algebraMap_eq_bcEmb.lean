-- Prove2me | solution 1 for GroundTheory.Global.ffMap_algebraMap_eq_bcEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:36:31.097386+00:00
-- url     : https://prove2.me/submissions/d38246d8-93bf-42ca-bd3e-d5446b3060a0

import Mathlib
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Theorems.hex_46.hex_15.Thm_GroundTheory_Global_ffMap_algebraMap
import Theorems.hex_9c.hex_36.Thm_GroundTheory_Global_ffMap_genX
import Theorems.hex_eb.hex_0c.Thm_GroundTheory_Global_ffMap_genY
import Theorems.hex_6a.hex_f6.Thm_GroundTheory_Global_ringHom_ext_functionField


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
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] (E : WeierstrassCurve F)
  [E.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (f : E.toAffine.FunctionField) :
    ffMap (algebraMap F F') E f = bcEmb (F' := F') E f := by
  have e : ffMap (algebraMap F F') E = (bcEmb (F' := F') E).toRingHom := by
    apply ringHom_ext_functionField
    · intro a
      rw [ffMap_algebraMap]
      show _ = bcEmb (F' := F') E (algebraMap F _ a)
      rw [AlgHom.commutes]
      exact (IsScalarTower.algebraMap_apply F F' (E.baseChange F').toAffine.FunctionField a).symm
    · rw [ffMap_genX]; exact (bcEmb_genX E).symm
    · rw [ffMap_genY]; exact (bcEmb_genY E).symm
  exact DFunLike.congr_fun e f
end GroundTheory.Global
