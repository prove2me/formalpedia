-- Prove2me | solution 1 for UpperTheory.Gal.G3.pGenSm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:42:38.698782+00:00
-- url     : https://prove2.me/submissions/dcecb9b6-0e0c-4218-b0a7-e0f1b8d88466

import Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverOfCompactB
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibre
import Definitions.hex_30.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactOfQProj
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_43.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PGenSm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_ed.hex_3b.Thm_GlobalTheory_ProjSpace_isProjOver_comp_of_isClosedImmersion
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_07.hex_7e.Thm_GlobalTheory_T_harrisTaylorIntegralModel_nonempty
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_68.hex_d4.Thm_GlobalTheory_UPel_HT_ES_IsPIsog_id
import Theorems.hex_e9.hex_5d.Thm_GlobalTheory_UPel_HT_ES_IsTj_id
import Theorems.hex_b3.hex_f6.Thm_GlobalTheory_UPel_HT_GenCmp_genModel_eq_genericFibre
import Theorems.hex_d6.hex_ad.Thm_GlobalTheory_UPel_HT_Model_isProjOver_of_compactB
import Theorems.hex_76.hex_9b.Thm_GlobalTheory_UPel_HT_quasiCompact_of_qProj
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_84.hex_07.Thm_GlobalTheory_ZM_isSeparated_of_isQProjOver
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (Lv IsTrans Integ KS Mem FEt KSEx KSNice)
open scoped TensorProduct
universe u
namespace UpperTheory.Gal.G3
theorem _root_.solution : GenSm := by
  intro p _ D R _ _ gb N X
  haveI : CharZero R := charZero_of_injective_algebraMap (algebraMap ℚ R).injective
  obtain ⟨M⟩ := GlobalTheory.T.harrisTaylorIntegralModel_nonempty p D R (GenCmp.baseOf gb) N.1 N.2.1 N.2.2
  obtain ⟨j, hoi, hci, hj, -⟩ := GenCmp.genModel_eq_genericFibre p D R (GenCmp.baseOf gb) R (RingHom.id R) gb
    rfl (fun _ => rfl) N.1 N.2.1 N.2.2 M X
  haveI := hoi
  haveI := hci
  haveI : IsQProjOver M.s := M.qproj
  haveI : SmoothOfRelativeDimension (D.a * (D.n - 1)) M.s := M.smooth
  haveI : IsSeparated M.s := GlobalTheory.ZM.isSeparated_of_isQProjOver M.qproj
  haveI : QuasiCompact M.s := quasiCompact_of_qProj M.qproj
  haveI : Smooth M.s := SmoothOfRelativeDimension.smooth (D.a * (D.n - 1)) M.s
  rw [← hj]
  refine ⟨inferInstance, inferInstance, inferInstance, fun hB => ?_⟩
  exact GlobalTheory.ProjSpace.isProjOver_comp_of_isClosedImmersion j
    (GlobalTheory.ProjSpace.isProjOver_pullback_snd (RingHom.id R)
      (Model.isProjOver_of_compactB p D R (GenCmp.baseOf gb) N.1 N.2.1 N.2.2 hB M))
end UpperTheory.Gal.G3
