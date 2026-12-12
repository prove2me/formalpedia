-- Prove2me | solution 1 for Formalism.MainNotions.tCV_of_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:08:51.458554+00:00
-- url     : https://prove2.me/submissions/e793d597-dd06-4c37-bf2a-4ac77c8160c7

import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_17.hex_fa.Def_Formalism_LocalToGlobal_GlobalTheory_TransposeBaseMatrixInfinity
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_5b.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchAllMembers
import Definitions.hex_4a.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_UpMatch
import Definitions.hex_28.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnDiaMatch0FHolds
import Definitions.hex_dc.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IntegralAtT0Lattice
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Theorems.hex_3e.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_holds
import Theorems.hex_9e.hex_8f.Thm_Formalism_MainNotions_RT_tCV_of_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}
namespace Formalism.MainNotions
theorem _root_.solution (Fm : FamP eps) (tCl : tCVTies Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u) :=
  tCV_of_tied Fm ColValS.colValOfTiedS_holds tCl
end Formalism.MainNotions
