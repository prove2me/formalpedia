-- Prove2me | solution 1 for Formalism.MainNotions.N.delta_input_one_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:38:26.06116+00:00
-- url     : https://prove2.me/submissions/8b2da2df-1cd4-461a-bb85-a8bc11e92824

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
import Theorems.hex_d6.hex_87.Thm_Formalism_MainNotions_DeltaInvariantLattices_thm1used_of
import Theorems.hex_74.hex_4c.Thm_Formalism_MainNotions_N_theorem_one_of_local_package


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
    Formalism.MainNotions.ElementDenominator.adm1 D HW F Cm := by
  unfold Formalism.MainNotions.ElementDenominator.adm1
  exact Formalism.MainNotions.DeltaInvariantLattices.thm1used_of (theorem_one_of_local_package D HW F Cm h56)
end Formalism.MainNotions.N
