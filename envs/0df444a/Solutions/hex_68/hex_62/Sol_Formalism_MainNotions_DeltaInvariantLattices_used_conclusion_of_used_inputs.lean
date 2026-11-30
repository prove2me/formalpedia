-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.used_conclusion_of_used_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:38:23.041983+00:00
-- url     : https://prove2.me/submissions/ed063dd9-1cea-4f57-8bb9-1b8fcdd23565

import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Theorems.hex_ae.hex_b1.Thm_Formalism_MainNotions_DeltaInvariantLattices_thm1used_of_N1used
import Theorems.hex_9e.hex_1e.Thm_Formalism_MainNotions_DeltaInvariantLattices_proposition_two_of_used_inputs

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
    {C : CmpOf D.loc D.locA HW F} (h : DeltaInvariantNormBound D HW F C) : UsedLocalConclusion D HW F C :=
  ⟨thm1used_of_N1used h, h.2.2.2.2.2.2.2.2.2.2.1, proposition_two_of_used_inputs h, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
end Formalism.MainNotions.DeltaInvariantLattices
