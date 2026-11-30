-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.TateCharpoly.homPt_zsmul_homId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:06:24.31345+00:00
-- url     : https://prove2.me/submissions/e5303fb9-bc97-47d9-adca-c3cfbe930c99

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open GroundTheory.Arith.Abelian.TateCharpoly
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
namespace GroundTheory.Arith.Abelian.TateCharpoly
theorem _root_.solution (n : ℤ) (P : E.toAffine.Point) :
    homPt (n • (homId : isogEnd E)) P = n • P := by
  rw [← homPointHom_apply, map_zsmul, homPointHom_apply, homPt_homId]
  rfl
end GroundTheory.Arith.Abelian.TateCharpoly
