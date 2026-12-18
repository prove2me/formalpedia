-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.Bo.StrictPre_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:35:11.700287+00:00
-- url     : https://prove2.me/submissions/8ef27e15-81a9-4857-93ad-699bec33f7a9

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_bd.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_LocIso
import Definitions.hex_be.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_LocUniq
import Definitions.hex_86.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictPre
import Theorems.hex_65.hex_25.Thm_P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictPreorder_forall__ofFn_714aa17e3b9e
import Theorems.hex_59.hex_fb.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_StrictPreorder_cls_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_3b.hex_6e.Thm_P2M_PIW_ENSpec_forall__ofFn_a8a2da7e4e0d
import Theorems.hex_22.hex_9d.Thm_P2M_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalSumDecomposition_forall__ofFn_baf090293512
import Theorems.hex_23.hex_f1.Thm_PI_WAU_B_cls_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
namespace PositivityTheory.Rg.BcB.F.FX.Bo
theorem _root_.solution : StrictPre := by
  intro E _ _ _ n P P' hS
  obtain ⟨hF, hc, hm⟩ := hS
  refine ⟨finCongr hc, fun i w => ?_, fun i τ => congrFun (hm i) τ⟩
  have hI : SIso ⟨P.N i, P.V i⟩ ⟨P'.N (Fin.cast hc i), P'.V (Fin.cast hc i)⟩ :=
    StrictPreorder.forall₂_ofFn hc (fun j => (⟨P.N j, P.V j⟩ : Σ M : ℕ, Submodule ℂ (Sm E M)))
      (fun j => (⟨P'.N j, P'.V j⟩ : Σ M : ℕ, Submodule ℂ (Sm E M))) hF i
  exact StrictPreorder.cls_eq _ _ hI (P'.discrete _) w (P.σ i w) (P'.σ _ w) (P.loc i w) (P'.loc _ w)
end PositivityTheory.Rg.BcB.F.FX.Bo
