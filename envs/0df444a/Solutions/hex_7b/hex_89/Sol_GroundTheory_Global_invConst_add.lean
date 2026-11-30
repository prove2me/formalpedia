-- Prove2me | solution 1 for GroundTheory.Global.invConst_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:01.629513+00:00
-- url     : https://prove2.me/submissions/7e960faa-6851-4073-92f9-c405c3cb0432

import Mathlib
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Theorems.hex_80.hex_f5.Thm_GroundTheory_Global_algebraMap_invConst
import Theorems.hex_7a.hex_43.Thm_GroundTheory_Global_isogCoeff_add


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
theorem _root_.solution {φ ψ χ : Isogeny E E'} (h : χ.1 = φ.1 + ψ.1) :
    invConst χ = invConst φ + invConst ψ :=
  (algebraMap F E.toAffine.FunctionField).injective (by
    rw [map_add, algebraMap_invConst, algebraMap_invConst, algebraMap_invConst, isogCoeff_add h])
end GroundTheory.Global
