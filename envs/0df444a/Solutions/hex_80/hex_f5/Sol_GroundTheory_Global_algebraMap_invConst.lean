-- Prove2me | solution 1 for GroundTheory.Global.algebraMap_invConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:04:03.466755+00:00
-- url     : https://prove2.me/submissions/48991982-3172-4162-9daf-7642105de23a

import Mathlib
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField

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
universe u
variable {F : Type u} [Field F]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') :
    algebraMap F E.toAffine.FunctionField (invConst φ) = isogCoeff φ :=
  (exists_algebraMap_eq_isogCoeff φ).choose_spec
end GroundTheory.Global
