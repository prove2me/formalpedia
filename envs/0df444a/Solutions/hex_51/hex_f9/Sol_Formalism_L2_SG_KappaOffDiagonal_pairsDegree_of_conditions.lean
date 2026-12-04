-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.pairsDegree_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:34.781975+00:00
-- url     : https://prove2.me/submissions/6cdc75f2-f105-43c2-bb55-b516c95d773e

import Mathlib
import Definitions.hex_3a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairsDegCutCOfSteps
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_ad.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GrowthOfBasic
import Definitions.hex_dc.hex_6e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryDimensionFormula
import Definitions.hex_12.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfConditions
import Theorems.hex_e7.hex_ff.Thm_Formalism_L2_SG_KappaOffDiagonal_pairsDegCutC_of_steps
import Theorems.hex_17.hex_7c.Thm_Formalism_L2_SG_Pf_SatGramLoc_reduction_structure_holds
import Theorems.hex_57.hex_d1.Thm_Formalism_L2_SG_Pf_fundExistsC_holds
import Theorems.hex_8a.hex_e1.Thm_Formalism_L2_SG_Pf_splitPrimeLoc_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.Full Formalism.L2.SG.KappaOffDiagonal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution (hFold : FoldOKC) (hOI : OOIntAllC) (hIV : IrrVecC) (hJP : JPosC) (hTy : TypeC) (hDl : DelC)
    (hDim : DimFormC) : Formalism.L2.SG.RowsConc.PairsDegCutC :=
  pairsDegCutC_of_steps hFold Formalism.L2.SG.Pf.fundExistsC_holds hOI hIV hJP hTy hDl hDim
    Formalism.L2.SG.Pf.splitPrimeLoc_holds Formalism.L2.SG.Pf.SatGramLoc.reduction_structure_holds
end Formalism.L2.SG.KappaOffDiagonal
