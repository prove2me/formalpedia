-- Prove2me | solution 1 for Formalism.L2.SG.NGLeaves.rowNGC_of_leaves3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:46:07.132195+00:00
-- url     : https://prove2.me/submissions/c8d16997-f51a-4f51-940f-e6f08036e9fe

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
import Definitions.hex_28.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOfR
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_37.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_VanishingOrbitalPoints
import Definitions.hex_f5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalInvariants
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_95.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormGramAtOrigin
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Definitions.hex_ff.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormRelHolds
import Definitions.hex_ef.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlInvHolds
import Definitions.hex_46.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalCount
import Definitions.hex_15.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PointUniformity
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_fb.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NGLeaves
import Theorems.hex_ba.hex_d2.Thm_P2M_Formalism_L2_SG_NGLeaves_rowNGC_of_leaves__47fb6a5a8cac
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_be.hex_1f.Thm_Formalism_L2_SG_FamDefs_stepFamC_of
import Theorems.hex_d5.hex_95.Thm_Formalism_L2_SG_NGCut_NormalCount_NormCount_holds
import Theorems.hex_b4.hex_35.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_NmlInv_holds
import Theorems.hex_44.hex_12.Thm_Formalism_L2_SG_NGHTie_hTie_of
import Theorems.hex_54.hex_d3.Thm_Formalism_L2_SG_NGPin_stepPinExists
import Theorems.hex_0c.hex_75.Thm_Formalism_L2_SG_Pf_formNGC_holds
import Theorems.hex_05.hex_3a.Thm_P2M_Formalism_L2_SG_PointUniformity_ptUnif__8a5406417e8a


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGLeaves
open Formalism.BasicNotions Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
namespace Formalism.L2.SG.NGLeaves
theorem _root_.solution
    (hOV : ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word),
      Formalism.L2.SG.TermOp.KExpCut.OOVanish (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') (X := X))
    (hB3 : Formalism.L2.SG.ThmBUseR.JointNormBoundRotatedUniform) (hAmp : Formalism.L2.SG.Pf.BDat.AmpUnif) (hRB : Formalism.L2.SG.Pf.BDatR.RowBDataUnifR)
    (hDict : ∀ k r : ℕ, 4 * r + 7 ≤ k → Formalism.L2.SG.NGDict.DictAll k r) (hB : StepChoiceConstantsC)
    (hG6 : ∀ D : D7, 4 * D.R.rS + 7 ≤ D.R.k → Formalism.L2.SG.FamDefs.LocalLowerBoundAllCosets D.R.k D.R.rS 9)
    (hHP : Formalism.L2.SG.NGHTie.HTPlace) (hHD : Formalism.L2.SG.NGHTie.HTDelta) (hHT : Formalism.L2.SG.NGHTie.HTTheta)
    (hG5 : Formalism.L2.SG.FamDefs.OrbitFamilyIdentityNonGeneric) (hW : Formalism.L2.SG.FamDefs.WeightsNG) (hG4 : Formalism.L2.SG.FamDefs.ProductStructureNonGeneric)
    (hE : Formalism.L2.SG.FamDefs.ExistNG) : Formalism.L2.SG.RowsConc.RowNGC :=
  rowNGC_of_leaves' hOV Formalism.L2.SG.NGCut.NormalVectorPairings.NmlInv_holds Formalism.L2.SG.NGCut.NormalCount.NormCount_holds hB3 hAmp Formalism.L2.SG.PointUniformity.ptUnif' hRB hDict hB
    Formalism.L2.SG.NGPin.stepPinExists Formalism.L2.SG.Pf.formNGC_holds
    (Formalism.L2.SG.FamDefs.stepFamC_of hG6 (Formalism.L2.SG.NGHTie.hTie_of hHP hHD hHT) hG5 hW hG4 hE)
end Formalism.L2.SG.NGLeaves
