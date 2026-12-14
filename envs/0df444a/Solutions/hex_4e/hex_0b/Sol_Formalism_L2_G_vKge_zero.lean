-- Prove2me | solution 1 for Formalism.L2.G.vKge_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:58:28.725358+00:00
-- url     : https://prove2.me/submissions/4c222db9-48d3-4725-85f1-32518ce428fa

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
import Theorems.hex_47.hex_65.Thm_Formalism_L2_G_chainK_zero
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (Y : LatInst D) (hm : 1 ≤ D.R.m) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (F : (D.gat u w hg).Fn) (g : ℝ) :
    (zeroCh Y).vKge u w hg F g := by
  have h0 : ((zeroCh Y).Ch u w hg).chainK D.R.m F = 0 := chainK_zero _ D.R.m hm F
  unfold LatInst.vKge vGeLat
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (D.gat u w hg).O
  refine ⟨ϖ, hϖ, ?_⟩
  rw [h0]
  exact Submodule.zero_mem _
end Formalism.L2.G
