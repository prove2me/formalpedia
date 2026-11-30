-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.proposition_two_of_used_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:06:03.933567+00:00
-- url     : https://prove2.me/submissions/b8a8a4c7-8551-4988-a08a-989eb5fcf583

import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Theorems.hex_00.hex_41.Thm_Formalism_MainNotions_DeltaInvariantLattices_herr_prop_two_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    {C : CmpOf D.loc D.locA HW F} (h : DeltaInvariantNormBound D HW F C) : prop2 D HW F :=
  (herr_prop_two_iff D HW F).2 ⟨h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
end Formalism.MainNotions.DeltaInvariantLattices
