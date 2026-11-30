-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.infiniteCompletionMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:56:47.038192+00:00
-- url     : https://prove2.me/submissions/0a3e7542-3ebb-4d07-8765-d04de4f3db2f

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_68.hex_86.Thm_GroundTheory_Global_AdeleBaseChange_completion_algebraMap_comap_apply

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
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
omit [NumberField M] [NumberField M']
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (τ : M ≃+* M') (w' : InfinitePlace M') (l : M) :
    infiniteCompletionMap τ w' (algebraMap M _ l) = algebraMap M' w'.Completion (τ l) :=
  letI : Algebra M M' := (τ : M →+* M').toAlgebra
  completion_algebraMap_comap_apply τ (fun _ ↦ rfl) w' l
end GroundTheory.Global.AdeleBaseChange
