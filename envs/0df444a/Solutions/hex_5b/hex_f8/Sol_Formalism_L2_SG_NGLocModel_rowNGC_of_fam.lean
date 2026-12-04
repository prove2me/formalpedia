-- Prove2me | solution 1 for Formalism.L2.SG.NGLocModel.rowNGC_of_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:23:43.536154+00:00
-- url     : https://prove2.me/submissions/bec02d35-17c4-48ab-881f-75f470b0c68d

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Theorems.hex_7a.hex_cd.Thm_Formalism_L2_SG_NGLocModel_stepLocPinnedC_of_fam
import Theorems.hex_13.hex_aa.Thm_Formalism_L2_SG_NGAnalytic_rowNGC_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGLocModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGLocModel
theorem _root_.solution (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hQ5 : ∀ D : D7, Formalism.MainNotions.NonGenericAndKTwoTheorems.Conclusion1 D 39) (hX : NondegenerateGramTuple)
    (hB : StepChoiceConstantsC) (hE : StepPinExists) (hT0 : StepTermVanish) (hF : StepFamC) (hT : StepThmBPinnedC)
    (hQ : CorankOneEquivalence) (hN : StepNormals) (hP : StepPoints) (hO : StepNormOne) : RowNGC := by
  exact rowNGC_of_loc hR hCh hX hB hE hT0 (stepLocPinnedC_of_fam hQ5 hF) hT hQ hN hP hO
end Formalism.L2.SG.NGLocModel
