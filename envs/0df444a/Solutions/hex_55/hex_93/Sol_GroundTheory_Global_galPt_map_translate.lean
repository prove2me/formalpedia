-- Prove2me | solution 1 for GroundTheory.Global.galPt_map_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:49:27.203106+00:00
-- url     : https://prove2.me/submissions/80bf2c14-82ac-47cb-b45f-66ce92eff630

import Mathlib
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Theorems.hex_2d.hex_1d.Thm_GroundTheory_Arith_Abelian_autPoint_some
import Theorems.hex_d0.hex_90.Thm_GroundTheory_Arith_Abelian_galFF_translate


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
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution [IsAlgClosed Ω] [DecidableEq Ω] (g : Ω ≃ₐ[F] Ω)
    (R : (E.baseChange Ω).toAffine.Point)
    (Q : ((E'.baseChange Ω).baseChange (E.baseChange Ω).toAffine.FunctionField).toAffine.Point) :
    galPt E E' g (Point.map (translate (E.baseChange Ω) R) Q) =
      Point.map (translate (E.baseChange Ω) (galPointsHom F Ω E g R)) (galPt E E' g Q) := by
  cases Q with
  | zero => rfl
  | some a b h =>
    rw [Point.map_some, galPt, autPoint_some, autPoint_some, Point.map_some]
    exact point_some_congr (galFF_translate E g R a) (galFF_translate E g R b)
end GroundTheory.Global
