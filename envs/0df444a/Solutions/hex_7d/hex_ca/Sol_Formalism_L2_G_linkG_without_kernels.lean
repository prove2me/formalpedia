-- Prove2me | solution 1 for Formalism.L2.G.linkG_without_kernels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:33.02473+00:00
-- url     : https://prove2.me/submissions/69821f4c-9ae7-4679-af59-c56857db4c5a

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
import Theorems.hex_96.hex_f9.Thm_Formalism_L2_G_admissible_family_no_kernel
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_14.Thm_Formalism_MainNotions_AuxBlock8_Pf_stmtF
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_54.hex_4a.Thm_Formalism_MainNotions_G_linkG_at_of
import Theorems.hex_97.hex_9e.Thm_Formalism_MainNotions_G_nuServed_ev
import Theorems.hex_04.hex_37.Thm_Formalism_MainNotions_G_servedGIdx_ev
import Theorems.hex_d0.hex_82.Thm_Formalism_MainNotions_G_sizeDataLat_ev
import Theorems.hex_76.hex_4f.Thm_Formalism_MainNotions_G_svBound_ev
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_3a.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_TransportedAlt_and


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
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h1 : Adm1F Fm) (h2 : Adm2F Fm) (h3 : Adm3F Fm) (h4 : Adm4F Fm) (h5 : Adm5F Fm) (h6 : Adm6F Fm) (h7 : Adm7F Fm)
    (h8 : Adm8F Fm) (h9 : Adm9F Fm)
    (hE : Ev Fm fun x i => TrivialStabiliserFiniteClasses (Fm.D x i)) (hY : Ev Fm fun x i => OperatorsPreserveLattices (Fm.D x i))
    (hLP : Ev Fm fun x i => CornerGLContinuity.OrbitLatticeBounds (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK)
    (hEp : Ev Fm fun x i => CornerGLContinuity.LatticeSandwich (Fm.D x i) (Fm.L x i) (Fm.Gx x i))
    (hd : NPDescF Fm) : LinkG Fm := by
  obtain ⟨hA, hG1⟩ := admissible_family_no_kernel Fm h1 h2 h3 h4 h5 h6 h7 h8 h9 hE hY hLP hEp hd
  obtain ⟨C, δ, hδ, hP'⟩ := AuxBlock8.Pf.stmtF Fm Fm.GK Fm.GK_nonneg Fm.Gx _ hA
  have hP'' : Ev Fm fun x i => AuxBlock8.Conclusion₂ (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK C ((Fm.L x i).sc.b ^ δ x) := hP'
  obtain ⟨x0, h⟩ := (((((hP''.and hG1).and (servedGIdx_ev Fm)).and (svBound_ev Fm)).and (nuServed_ev Fm)).and
    (sizeDataLat_ev Fm hd)).and (Ev.x1 Fm)
  refine ⟨4 * |C| + 1, x0, δ, hδ, fun x hx i => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hp, hg⟩, hs⟩, hv⟩, hi⟩, hf⟩, hx1⟩ := h x hx i
  exact linkG_at_of (Fm.Gx x i) (zeroCh (Fm.Gy x i)) Fm.GK Fm.GK_nonneg C _ (Fm.gatT x i) (Fm.fills x hx1 i)
    hf (Fm.supp_sat x hx1 i) (Fm.latTied x hx1 i) (Fm.nuDef x hx1 i) hp.1 hp.2.1 hp.2.2.2.2.1 hg.2 hs hv hi
end Formalism.L2.G
