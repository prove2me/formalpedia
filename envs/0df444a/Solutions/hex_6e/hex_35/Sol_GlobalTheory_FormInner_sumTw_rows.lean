-- Prove2me | solution 1 for GlobalTheory.FormInner.sumTw_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T10:34:31.347231+00:00
-- url     : https://prove2.me/submissions/c85e843d-8448-4851-afc4-b408d6eca6ab

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JumpsCardOfBuilt
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStabFrame
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLarge
import Definitions.hex_51.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemStdLatticeIffIntegralCoords
import Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_AddCharThetaLawRearrangementIdentity
import Definitions.hex_8c.hex_76.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ActEEqOfConjRelated
import Definitions.hex_38.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPlaceInnerProductClassSumRows
import Theorems.hex_6b.hex_d7.Thm_GlobalTheory_FormInner_classSum_twisted_std
import Theorems.hex_4a.hex_d0.Thm_GlobalTheory_FormInner_orthFrame_of_vStd
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Fc_RowE_imp
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_Fc_Row_imp
import Theorems.hex_96.hex_e8.Thm_GlobalTheory_GLm_MirSum_base
import Theorems.hex_f3.hex_73.Thm_GlobalTheory_Mem_StdSize_vstd_size_ev
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_89.hex_f2.Thm_GlobalTheory_Mem_Top_GroupRetwisting_lg_all
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_10.hex_83.Thm_GlobalTheory_Mem_Top_evG_of_ev
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_SerSys_LabParam_char
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_d4.hex_1a.Thm_GlobalTheory_TwistField_OneMapOverL_pins
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.IndefR.RecTie Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.CoefDuty GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FormInner
namespace GlobalTheory.FormInner
theorem _root_.solution : OverRows fun _ _ _ _ w Z _ _ z _ Y => ∀ (M : MtFam (w.st Z).toD7) tup Q, MtAd Y M → MtInput (w.st Z).toD7 M tup Q → SumTw (w.st Z).toD7 M := by
  refine (GlobalTheory.Mem.Top.evG_of_ev GlobalTheory.Mem.StdSize.vstd_size_ev).imp fun K _ _ _ _ hK =>
    GlobalTheory.Mem.Top.GroupRetwisting.lg_all K fun B f T hO _ w _ Z Wt hX z p0 Y _ _ _ _ _ M tup Q a hin v hv j h1 h2 => ?_
  obtain ⟨hV, -⟩ := hK (w.st Z) hO
  obtain ⟨hB, hM⟩ : (∀ i, Formalism.IndefR.Lev.IsBaseFrame (Formalism.IndefR.Links.Vc (w.st Z).toD7 i) (z.R.βV i) (z.R.ΛV i) 1) ∧
      z.R.toRealDat.IsModels := by
    refine ⟨fun i => ?_, z.pins.char.base.models⟩
    obtain ⟨c, hc⟩ := z.pins.char.base.lev.βV i
    rwa [one_pow] at hc
  exact classSum_twisted_std Y hM hB a (fun i => orthFrame_of_vStd i (hV i)) hin v j h1 h2 hv
end GlobalTheory.FormInner
