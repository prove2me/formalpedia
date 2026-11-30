-- Prove2me | solution 1 for GroundTheory.Global.isogBaseChange_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:08.707245+00:00
-- url     : https://prove2.me/submissions/a51778e5-92e9-46ab-827b-3aadade2192e

import Mathlib
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Theorems.hex_26.hex_f9.Thm_GroundTheory_Arith_Abelian_Isogeny_val_eq
import Theorems.hex_1a.hex_0b.Thm_GroundTheory_Global_isogBaseChange_val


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
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic] [DecidableEq F']
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') :
    (isogBaseChange (F' := F') φ).y = bcEmb (F' := F') E φ.y := by
  show yOf _ (isogBaseChange (F' := F') φ).1 = _
  rw [isogBaseChange_val, φ.val_eq, Point.map_some]
  rfl
end GroundTheory.Global
