-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.PendLayer.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:57:42.01011+00:00
-- url     : https://prove2.me/submissions/66934062-bf93-470a-81e2-3da5431cff8e

import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCanonicalModuleSuccessor
import Definitions.hex_16.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsAOfJumpCount
import Definitions.hex_0f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralLocalStableIntegralStatement
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JumpsCardOfBuilt
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallySizesCongruencesHostFactsColumnChoices
import Definitions.hex_36.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTiedRealizationPlace
import Definitions.hex_bc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardGLResidueTypePrimeDvdCardTypeGroup
import Definitions.hex_77.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerTer
import Definitions.hex_ce.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerBis
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DepthZeroEigenSpanAdmissible
import Theorems.hex_91.hex_f2.Thm_GlobalTheory_HeightCounting_Up_PendLayer_atMem_imp
import Theorems.hex_55.hex_1a.Thm_GlobalTheory_HeightCounting_Up_PendLayer_atMem_and
import Theorems.hex_4b.hex_06.Thm_GlobalTheory_HeightCounting_Up_PendLayer_atMem_of_evLgG
import Theorems.hex_a9.hex_aa.Thm_GlobalTheory_HeightCounting_Up_PendLayer_at_pin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_44.hex_b3.Thm_Formalism_FourierDecayAlt_P_UnipotentUpperFacts_agree
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c1.hex_cc.Thm_GlobalTheory_ArcDataDescent_agree
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_58.hex_e2.Thm_GlobalTheory_HeightCounting_JumpsAt_jumpsCard_atMem
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_HeightCounting_Up_sizes_host_at_record
import Theorems.hex_2e.hex_70.Thm_GlobalTheory_HeightCounting_Up_tied_of_layer
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_Pst_NoLog_IsLogP_gal
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_Published_GreenCuspidal_green
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_T_central_local_stable_integral
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZH_TorsionSection_agree
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d4.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_M_eq_fe7f6db0c9eb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.PendLayer
variable {hL : GlobalTheory.Published.LocalLanglandsGL}
namespace GlobalTheory.HeightCounting.Up.PendLayer
theorem _root_.solution : HtCard → PrN → GlobalTheory.Published.DepthZeroWild → GlobalTheory.Published.DepthZeroSupport → ∀ hL : GlobalTheory.Published.LocalLanglandsGL,
    AtMem hL fun _ _ _ _ w Z _ _ t nch n c => PairedCharacterCondition.tieChi (D := w.D Z) ∧ ∃ Q : PairedCharacterCondition.Pend (w.D Z), PairedCharacterCondition.admDZ Q ∧ GlobalTheory.Pass.EigSpan Q := by
  intro hH hP hW hS hL
  have h1 := atMem_and (GlobalTheory.T.central_local_stable_integral hL) (atMem_and (GlobalTheory.HeightCounting.JumpsAt.jumpsCard_atMem hH hL)
    (atMem_and (GlobalTheory.HeightCounting.Up.tied_of_layer hP hL) (atMem_of_evLgG (hL := hL) GlobalTheory.HeightCounting.Up.sizes_host_at_record)))
  refine atMem_imp h1 fun K B f T w Z Wt p0 t nch n c h => ?_
  obtain ⟨⟨hcen, hzl, hci⟩, hJ, ⟨X, hpin, -⟩, -, -, hroots, -⟩ := h
  have hM : X.P.M = c.a.all.gal.mt := hpin.M_eq
  exact at_pin hP hW hS (w.D Z) X.P X.X X.agree hJ hpin.lab hpin.green hpin.chiT (hM ▸ hcen) hzl hci hroots
end GlobalTheory.HeightCounting.Up.PendLayer
