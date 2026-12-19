-- Prove2me | solution 1 for PositivityTheory.tft.places_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T03:54:25.153369+00:00
-- url     : https://prove2.me/submissions/97f15b02-040e-4f21-87a0-6d871fc686c4

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
import Theorems.hex_5f.hex_10.Thm_PositivityTheory_tft_PlacesPf_split_iff
import Theorems.hex_d0.hex_83.Thm_PositivityTheory_tft_PlacesPf_split_infinite
import Theorems.hex_be.hex_8c.Thm_PositivityTheory_tft_PlacesPf_unr_cofinite
import Theorems.hex_bc.hex_15.Thm_PositivityTheory_tft_PlacesPf_unique_of_not_split
import Theorems.hex_69.hex_3d.Thm_PositivityTheory_tft_PlacesPf_absNorm_eq
import Theorems.hex_e6.hex_83.Thm_PositivityTheory_tft_PlacesPf_cont_iso
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_bf.hex_9b.Thm_GlobalTheory_AnisoSize_absNorm_eq
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d7.hex_10.Thm_GlobalTheory_LFun_InertChart_absNorm_eq
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_85.hex_27.Thm_GlobalTheory_UU_ExpFUniq_split_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Module GroundTheory.Global GroundTheory.Global.SemiLocal Topology
namespace PositivityTheory.tft
theorem _root_.solution : UpperTheory.ConvolutionTheory.T.Places := by
  intro F E _ _ _ _ _ _ hp
  refine ⟨?_, PositivityTheory.tft.PlacesPf.unr_cofinite, fun v => nonempty_placesOver E v,
    PositivityTheory.tft.PlacesPf.unique_of_not_split hp, PositivityTheory.tft.PlacesPf.absNorm_eq,
    fun v w i hi hc => PositivityTheory.tft.PlacesPf.cont_iso v w i hi hc⟩
  have := PositivityTheory.tft.PlacesPf.split_infinite (F := F) (E := E)
  have hset : {v : HeightOneSpectrum (𝓞 F) | UpperTheory.ConvolutionTheory.GM.Split E v} = {v | SplitsCompletely E v} :=
    Set.ext fun v => PositivityTheory.tft.PlacesPf.split_iff v
  rw [hset]
  exact this
end PositivityTheory.tft
