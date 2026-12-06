-- Prove2me | solution 2 for PositivityTheory.ThKEst.cuspRapid_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:53.651646+00:00
-- url     : https://prove2.me/submissions/5ce89c2b-ab95-490d-9a8f-e16f079de40d

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_77.hex_71.Thm_PositivityTheory_ThKEst_CuspR_exists_herm
import Theorems.hex_d8.hex_ee.Thm_PositivityTheory_ThKEst_CuspR_perp_iff
import Theorems.hex_55.hex_2b.Thm_PositivityTheory_ThKEst_CuspR_mem_cols
import Theorems.hex_f3.hex_43.Thm_PositivityTheory_ThKEst_CuspR_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_cf.hex_97.Thm_GlobalTheory_SiegelSet_ug_eq_hr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
open CuspR
namespace PositivityTheory.ThKEst
theorem _root_.solution (hS : GlobalTheory.Published.SiegelSetUnitary) (hU : UMGSmooth) : CuspRapid := by
  intro F E _ _ _ _ _ σ h τ d W hJ f h1 h2 h4 h5 N
  have hσ := sigma_sigma h
  obtain ⟨c, hc, hJ'⟩ := exists_herm h hJ
  obtain ⟨C, hC⟩ := core hS h hJ' τ (UG (cA σ) (incM F W.J)) (ug_eq_hr hσ hc) f h1 h2 (hU F E σ h τ d W hJ f h2) h4
    (fun r C hr hl hi => by
      have e : (fun z => (cT (σ : E →+* E) C * (c • W.J.map σ)) *ᵥ z = 0) =
          fun z => ∀ u ∈ Submodule.span E (Set.range Cᵀ), form σ W.J z u = 0 :=
        funext fun z => propext (perp_iff hσ hJ hc C z).symm
      rw [e]
      refine h5 _ (fun h0 => ?_) fun u hu => (perp_iff hσ hJ hc C u).2 ?_
      · exact hl.ne_zero ⟨0, hr⟩ ((Submodule.eq_bot_iff _).1 h0 _ (Submodule.subset_span ⟨_, rfl⟩))
      · obtain ⟨a, rfl⟩ := mem_cols hu
        rw [mulVec_mulVec, hi, zero_mulVec]) N
  refine ⟨C, fun g => ?_⟩
  obtain ⟨γ, hγ, e⟩ := hC g
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) (norm_nonneg _)) e
  exact NNReal.coe_le_coe.2 (ciInf_le' (fun γ : ratU σ W.J => ht (γ.1 * g)) ⟨γ, hγ⟩)
end PositivityTheory.ThKEst
