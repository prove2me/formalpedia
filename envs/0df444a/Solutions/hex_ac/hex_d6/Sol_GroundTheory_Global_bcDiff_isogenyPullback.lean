-- Prove2me | solution 1 for GroundTheory.Global.bcDiff_isogenyPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:25:52.492132+00:00
-- url     : https://prove2.me/submissions/936532cb-4cb5-4bc6-aa56-4cddde89557d

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Theorems.hex_5f.hex_e5.Thm_GroundTheory_Global_bcDiff_omegaAt
import Theorems.hex_2f.hex_42.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential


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
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable [DecidableEq F'] {E} {E' : WeierstrassCurve F}
variable [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') :
    bcDiff (F' := F') E (isogenyPullback φ (invariantDifferential E')) =
      isogenyPullback (isogBaseChange (F' := F') φ) (invariantDifferential (E'.baseChange F')) := by
  rw [isogenyPullback_invariantDifferential, isogenyPullback_invariantDifferential, bcDiff_omegaAt]
  rfl
end GroundTheory.Global
