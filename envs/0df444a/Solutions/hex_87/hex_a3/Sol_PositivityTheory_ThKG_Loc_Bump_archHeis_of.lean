-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.archHeis_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:29.30761+00:00
-- url     : https://prove2.me/submissions/6aec6440-dac7-4824-86b1-aef11bf09efc

import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_3b.hex_22.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchHeisOf
import Theorems.hex_14.hex_6b.Thm_PositivityTheory_ThKG_Loc_Bump_schr_acts
import Theorems.hex_30.hex_f2.Thm_PositivityTheory_ThKG_Loc_Bump_at_lin
import Theorems.hex_e4.hex_97.Thm_PositivityTheory_ThKG_Loc_Bump_std_ne_one
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompanionTheory_AdelicHeis_schr_mem_and_thetaSum
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open scoped Classical
variable {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution : ArchHeis := by
  intro F E _ _ _ _ _ σ B n d X W M hB
  refine ⟨fun u => (GlobalTheory.CompanionTheory.AdelicHeis.schr_mem_and_thetaSum F _ B.ψ hB.std.1 (std_ne_one hB.std) hB.std.2.1).1 _, fun u hu f => ?_⟩
  exact ⟨_, schr_acts hB.std _ _ (at_lin ((LinearMap.fst _ _ _).comp M.co.e.toLinearMap) hu)
    (at_lin ((LinearMap.snd _ _ _).comp M.co.e.toLinearMap) hu) f⟩
end PositivityTheory.ThKG.Loc.Bump
