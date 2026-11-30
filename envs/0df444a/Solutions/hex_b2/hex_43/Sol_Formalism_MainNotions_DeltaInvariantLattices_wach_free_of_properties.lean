-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.wach_free_of_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:31:25.386078+00:00
-- url     : https://prove2.me/submissions/b4d96221-1d23-4bf5-8bf8-39560f41df6d

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Theorems.hex_04.hex_e3.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_first_iff_free_monoidal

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
    (h : P1 D HW F) : WachLatticeFreeGlobal D HW F := ((wach_first_iff_free_monoidal D HW F).1 h).1
end Formalism.MainNotions.DeltaInvariantLattices
