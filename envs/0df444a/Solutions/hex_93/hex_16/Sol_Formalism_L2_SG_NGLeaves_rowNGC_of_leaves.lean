-- Prove2me | solution 1 for Formalism.L2.SG.NGLeaves.rowNGC_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:11:42.889101+00:00
-- url     : https://prove2.me/submissions/3684d69f-2590-441c-b637-1f9d85402f30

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
import Theorems.hex_66.hex_41.Thm_Formalism_L2_SG_NGLeaves_ranks_of_dictionary
import Theorems.hex_21.hex_f1.Thm_Formalism_FourierDecayAlt_Final_pn_rowNGJoint
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_04.Thm_Formalism_FourierDecayAlt_P_norm_chain
import Theorems.hex_77.hex_df.Thm_Formalism_L2_SG_NGCut_CorankRelation_corankOne_equivalence_holds
import Theorems.hex_ee.hex_ce.Thm_Formalism_L2_SG_NGCut_NormalInvariants_stepNormals_of
import Theorems.hex_5d.hex_11.Thm_Formalism_L2_SG_NGCut_VanishingOrbitalPoints_stepNormOne_of_ooVanish
import Theorems.hex_99.hex_69.Thm_Formalism_L2_SG_NGCut_VanishingOrbitalPoints_stepPoints_of_ooVanish
import Theorems.hex_5b.hex_f8.Thm_Formalism_L2_SG_NGLocModel_rowNGC_of_fam
import Theorems.hex_1b.hex_83.Thm_Formalism_L2_SG_NGVanish_stepTermVanish_of_form
import Theorems.hex_ee.hex_b0.Thm_Formalism_L2_SG_Pf_BDatR_stepThmBPinnedC_ofR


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
    (hNml : Formalism.L2.SG.NGCut.NormalInvariants.NmlInv) (hNC : Formalism.L2.SG.NGCut.NormalInvariants.NormCount)
    (hB3 : Formalism.L2.SG.ThmBUseR.JointNormBoundRotatedUniform) (hAmp : Formalism.L2.SG.Pf.BDat.AmpUnif) (hPt : Formalism.L2.SG.Pf.BDat.PtUnif)
    (hRB : Formalism.L2.SG.Pf.BDatR.RowBDataUnifR)
    (hDict : ∀ k r : ℕ, 4 * r + 7 ≤ k → Formalism.L2.SG.NGDict.DictAll k r)
    (hX : NondegenerateGramTuple) (hB : StepChoiceConstantsC) (hE : StepPinExists) (hF : Formalism.L2.SG.NGVanish.FormNGC)
    (hFam : Formalism.L2.SG.NGLocModel.StepFamC) : Formalism.L2.SG.RowsConc.RowNGC :=
  Formalism.L2.SG.NGLocModel.rowNGC_of_fam Formalism.FourierDecayAlt.Final.pn_rowNGJoint Formalism.FourierDecayAlt.P.norm_chain (ranks_of_dictionary hDict) hX
    hB hE (Formalism.L2.SG.NGVanish.stepTermVanish_of_form hF) hFam
    (Formalism.L2.SG.Pf.BDatR.stepThmBPinnedC_ofR hB3 hAmp hPt hRB) Formalism.L2.SG.NGCut.CorankRelation.corankOne_equivalence_holds
    (Formalism.L2.SG.NGCut.NormalInvariants.stepNormals_of hNml hNC (Formalism.L2.SG.NGCut.VanishingOrbitalPoints.stepNormOne_of_ooVanish hOV))
    (Formalism.L2.SG.NGCut.VanishingOrbitalPoints.stepPoints_of_ooVanish hOV) (Formalism.L2.SG.NGCut.VanishingOrbitalPoints.stepNormOne_of_ooVanish hOV)
end Formalism.L2.SG.NGLeaves
