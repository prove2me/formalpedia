-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.lowest_K_type_bound_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:51.265434+00:00
-- url     : https://prove2.me/submissions/fec7f027-fe67-488f-ae6c-cf874262ddca

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_7e.hex_a1.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_lowest_K_type_bound_of_mult_one
import Theorems.hex_03.hex_db.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_laRightK_proved
import Theorems.hex_7e.hex_bc.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_dsConjK_proved
import Theorems.hex_e2.hex_6a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_laLeftS_proved

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.BasicNotions
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (D : D7) (Ch Cg : ℝ) (h2 : Formalism.MainNotions.PlaceDegreeData.adm2 D) (hSm : KFinSmooth) (hQ : QuotRightInv) :
    Formalism.MainNotions.BesselShellMomentBounds.LowestKTypeRightInvariant D Ch Cg :=
  lowest_K_type_bound_of_mult_one D Ch Cg h2 hSm hQ laLeftS_proved laRightK_proved dsConjK_proved
end Formalism.MainNotions.LowestKTypeMultiplicity
