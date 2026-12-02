-- Prove2me | solution 1 for Formalism.MainNotions.N.local_input_ten_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:47:45.708148+00:00
-- url     : https://prove2.me/submissions/f0a47fe8-d851-411a-abed-d774a7d7c578

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_2c.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LocalInputFourteenOfLocal
import Theorems.hex_2c.hex_b5.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_characterisation_of_tenth
import Theorems.hex_a0.hex_ca.Thm_Formalism_MainNotions_N_tenth_clause_of_local_package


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
    Formalism.MainNotions.LiftingTheory.adm10 D HW F := by
  unfold Formalism.MainNotions.LiftingTheory.adm10
  exact Formalism.MainNotions.DeltaInvariantLattices.wach_characterisation_of_tenth (tenth_clause_of_local_package D HW F Cm h56)
end Formalism.MainNotions.N
