-- Prove2me | solution 1 for Formalism.MainNotions.N.local_input_fifteen_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:47:43.381282+00:00
-- url     : https://prove2.me/submissions/82a9ecd5-8bc4-4269-88d5-87f06d0a6ce8

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_2c.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LocalInputFourteenOfLocal
import Theorems.hex_a1.hex_9b.Thm_Formalism_MainNotions_N_second_dual_of_local_package


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h56 : Formalism.MainNotions.DeltaInvariantLattices.aux₃ D HW F Cm) :
    Formalism.MainNotions.LiftingTheory.adm15 D HW F := by
  unfold Formalism.MainNotions.LiftingTheory.adm15
  exact second_dual_of_local_package D HW F Cm h56
end Formalism.MainNotions.N
