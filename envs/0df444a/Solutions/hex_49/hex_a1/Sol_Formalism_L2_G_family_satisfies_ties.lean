-- Prove2me | solution 1 for Formalism.L2.G.family_satisfies_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:58:22.039015+00:00
-- url     : https://prove2.me/submissions/9522990c-ddb9-4580-8e68-bdd632fcd4e0

import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_f7.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Definitions.hex_ee.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrvAndKernelCommutationUpToUnitsOfRests
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
import Definitions.hex_3c.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
import Definitions.hex_64.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_WittIdentPI
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Definitions.hex_bb.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Theorems.hex_aa.hex_d2.Thm_Formalism_L2_G_system_of_local_data
import Theorems.hex_e1.hex_5b.Thm_Formalism_L2_G_hypIAt_ev
import Theorems.hex_aa.hex_62.Thm_Formalism_L2_G_Model_lpBaseChange
import Theorems.hex_0a.hex_b6.Thm_Formalism_L2_G_Model_modelSandwichG_of_ties
import Theorems.hex_b2.hex_1e.Thm_Formalism_L2_G_Model_operators_preserve_lattices
import Theorems.hex_f6.hex_3a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_stmt6G
import Theorems.hex_ed.hex_9d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_stmtF_proved
import Theorems.hex_aa.hex_eb.Thm_Formalism_MainNotions_G_Joints_hypIIAt_fam
import Theorems.hex_e8.hex_50.Thm_Formalism_MainNotions_G_TopChoiceBounds_stmtF_proved


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
namespace Formalism.L2.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : Fam Fm) (hCN : CornerGLContinuity.FamilyWindowLogBound Fm) (hLa : 0 < Fm.GK.La) : Fam1 Fm where
  p6G := ⟨0, fun x _ i => FormalGroupSystem.Pf.stmt6G _ _ _ _ _⟩
  p05 := FormalGroupSystem.Pf.stmtF_proved Fm
  gatE := h.gatE
  gatY := ⟨0, fun x _ i u w hg => Model.operators_preserve_lattices _ _⟩
  stdSub := h.stdSub
  lpBC := Model.lpBaseChange
  hypII := Joints.hypIIAt_fam Fm hCN
  model := ⟨0, fun x _ i => Model.modelSandwichG_of_ties _ (Fm.gatT x i)⟩
  localSystemLowTerm := by
    obtain ⟨x0, h0⟩ := h.localSystemLowTerm
    exact ⟨x0, fun x hx i => system_of_local_data _ _ _ (h0 x hx i)⟩
  localSystemSizeLowTerm := by
    obtain ⟨x0, h0⟩ := h.localSystemSizeLowTerm
    exact ⟨x0, fun x hx i => system_of_local_data _ _ _ (h0 x hx i)⟩
  hypI := hypIAt_ev Fm hLa hCN
end Formalism.L2.G
