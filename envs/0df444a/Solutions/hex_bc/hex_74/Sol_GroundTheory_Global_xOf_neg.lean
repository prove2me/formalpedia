-- Prove2me | solution 1 for GroundTheory.Global.xOf_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:06.53004+00:00
-- url     : https://prove2.me/submissions/b913da0b-9c95-468e-95be-a56a9d93d1cf

import Mathlib
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree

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
open scoped Polynomial.Bivariate
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F)
namespace GroundTheory.Global
theorem _root_.solution {K : Type*} [Field K] {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    xOf W (-P) = xOf W P := by
  cases P with
  | zero => rfl
  | some x y h => rfl
end GroundTheory.Global
