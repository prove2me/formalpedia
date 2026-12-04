-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.arc_coordinates_final
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:52:16.587642+00:00
-- url     : https://prove2.me/submissions/1c9447c8-1771-42ce-a128-8fe5105ccd8a

import Definitions.hex_95.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrobeniusLevels
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_6c.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesFinal
import Theorems.hex_ab.hex_e8.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_memCritL_of
import Theorems.hex_6d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_of_frobenius_levels
import Theorems.hex_e1.hex_45.Thm_Formalism_MainNotions_UnusedSlot80_lev0MprL_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hA : AdmArcA D HW F Cm) (h1f : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeFreeGlobal D HW F) (h11 : Formalism.MainNotions.RamifiedCoefficientChains.adm11 D) :
    ArcLiftingCoordinates D HW F Cm :=
  arc_coordinates_of_frobenius_levels D HW F Cm hA hA.2.1 hA.2.2.2.1
    (lev0MprL_of D HW F Cm hA (Formalism.MainNotions.N.Pv.LocalLengthBound.memCritL_of D HW F Cm h1f hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 h11))
end Formalism.MainNotions.UnusedSlot80
