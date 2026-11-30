-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.gamma_semisimple_local_of_consequences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:58:21.473912+00:00
-- url     : https://prove2.me/submissions/99ede6ad-5f6f-4a4c-988a-f7af824bf6f8

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Theorems.hex_1b.hex_49.Thm_Formalism_MainNotions_DeltaInvariantLattices_gamma_semisimple_of_consequences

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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    (h : cons D HW F) : gammaSemisimpleQuotientGlobal D HW F :=
  fun l _ K s LL g => gamma_semisimple_of_consequences _ _ (h l K s LL g)
end Formalism.MainNotions.DeltaInvariantLattices
