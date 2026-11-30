-- Prove2me | solution 1 for GroundTheory.Global.infiniteDecomposition_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:26:05.678624+00:00
-- url     : https://prove2.me/submissions/4ca0ce23-0166-43cb-9b60-21522bf24d4b

import Mathlib
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion GroundTheory.GroupCoh
open scoped NumberField.LiesOver
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (w : InfinitePlace L)
variable {w}
variable (w)
variable {w}
namespace GroundTheory.Global
theorem _root_.solution (σ : MulAction.stabilizer Gal(L/K) w) (x : w.Completion) :
    σ • x = completionRingHomOf σ.2 x :=
  rfl
end GroundTheory.Global
