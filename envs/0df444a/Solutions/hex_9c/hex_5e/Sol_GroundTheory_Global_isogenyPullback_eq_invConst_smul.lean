-- Prove2me | solution 1 for GroundTheory.Global.isogenyPullback_eq_invConst_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:35:57.265596+00:00
-- url     : https://prove2.me/submissions/5f5ba48f-b75b-4385-9022-c89194f3006d

import Mathlib
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Theorems.hex_80.hex_f5.Thm_GroundTheory_Global_algebraMap_invConst
import Theorems.hex_af.hex_b9.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential_eq_smul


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
    isogenyPullback φ (invariantDifferential E') = invConst φ • invariantDifferential E := by
  rw [isogenyPullback_invariantDifferential_eq_smul, ← algebraMap_invConst, algebraMap_smul]
end GroundTheory.Global
