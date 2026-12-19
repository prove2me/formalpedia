-- Prove2me | solution 1 for UpperTheory.Zero.ConvolutionTheory.EB.cmbEll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:56:58.536178+00:00
-- url     : https://prove2.me/submissions/8dd98678-1393-40c5-b4c2-5b76e7e4510f

import Definitions.hex_67.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
import Definitions.hex_43.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_AdelRep
import Definitions.hex_90.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PGrowth
import Definitions.hex_4e.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IntegrableCut
import Definitions.hex_29.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_Count1
import Definitions.hex_57.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterHolds
import Definitions.hex_16.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramified
import Definitions.hex_76.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CmbEllOf
import Theorems.hex_64.hex_85.Thm_UpperTheory_Zero_ConvolutionTheory_EB_trM_pt
import Theorems.hex_16.hex_b8.Thm_CompanionTheory_Rg_BcB_G3_ClsEqP_GA
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_ee.hex_8e.Thm_GlobalTheory_CompanionTheory_UnrCM_nontrivial_infinitePlace
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_52.hex_87.Thm_GlobalTheory_InertParity_Ev_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_LFun_IsHeckeF_pow
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_5e.hex_97.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_one
import Theorems.hex_ba.hex_4d.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_pow
import Theorems.hex_15.hex_8f.Thm_PositivityTheory_Rg_BcB_F_Growth_trM_sum
import Theorems.hex_fb.hex_3c.Thm_PositivityTheory_Rg_BcB_F_ellLin_holds
import Theorems.hex_27.hex_12.Thm_PositivityTheory_Rg_BcB_G3_ClsEqP_GA
import Theorems.hex_54.hex_94.Thm_PositivityTheory_Rg_BcB_G3_g3
import Theorems.hex_b1.hex_4a.Thm_PositivityTheory_Rg_BcB_G8_global_character_holds
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.Zero UpperTheory.Zero.ConvolutionTheory UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
namespace UpperTheory.Zero.ConvolutionTheory.EB
theorem _root_.solution (hT : CmbTest) (hS : SeenFam) (hSl : PositionTest) (hL : LefL) (hF : FfAlg) : CmbEll := by
  intro E _ _ _ hU a b l₁ l₂ D A μ₁ μ₂ h₁ h₂
  haveI := GlobalTheory.CompanionTheory.UnrCM.nontrivial_infinitePlace E hU
  haveI := A.ha
  haveI := A.hb
  haveI : BorelSpace (G a) := ⟨rfl⟩
  haveI : BorelSpace (G b) := ⟨rfl⟩
  haveI : BorelSpace (GA E a) := ⟨rfl⟩
  haveI : BorelSpace (GA E b) := ⟨rfl⟩
  obtain ⟨c, hc, h4⟩ := global_character_holds E hU a b μ₁ μ₂ A.μa A.μb
  by_cases hv : A.blk.vol = 0
  · exact ⟨1, one_ne_zero, fun S _ _ hS' => absurd hv (hF E a b l₁ l₂ D A S hS').1⟩
  refine ⟨A.blk.vol⁻¹ * c * 2 ^ ((a + b) * Fintype.card (InfinitePlace E)),
    mul_ne_zero (mul_ne_zero (inv_ne_zero hv) hc) (pow_ne_zero _ two_ne_zero), ?_⟩
  intro S Z L hSec hZ u₁ u₂ hu₁ hu₂ φ T e₁ e₂ k C R hφ hreg hIn hR hC
  obtain ⟨c₀, hc₀, ht⟩ := hT E a b l₁ l₂ D A S Z L hSec hZ u₁ u₂ hu₁ hu₂
  have ht' := (ht φ T _ _ C R hφ hreg hR hC).1
  have hr : 0 ≤ c₀ * (1 + R) := mul_nonneg hc₀ (by linarith)
  obtain ⟨-, hseen, htest, -⟩ := (hS E a b S Z L hZ φ T e₁ e₂ hφ hIn).2 k
  obtain ⟨hln, -, hsl⟩ := hSl E a b S Z L hZ
  have h3 := G3.g3 E hU a b S hSec l₁ l₂ _ htest (by
    obtain ⟨w, hw, hw'⟩ := hreg
    exact ⟨w, (hZ w hw).1, by rw [fam, if_pos hw]; exact hw'⟩)
  have one : ∀ j ∈ C.s, ellSum2 μ₁ μ₂ (trM (C.t j).Φ A.tw) =
      A.blk.vol⁻¹ * c * 2 ^ ((a + b) * Fintype.card (InfinitePlace E)) * (C.t j).val (chi l₁) (chi l₂) *
        geomSt2 S l₁ l₂ (fam Z T φ e₁ e₂ k) := fun j hj => by
    obtain ⟨ok, hψ, -, -⟩ := hC j hj
    have e := trM_pt A S u₁ u₂ _ _ (C.t j) hψ
    have e' : adel S u₁ u₂ ((C.t j).arch (Tl l₁) (Tl l₂)) (intersection_update_fsHerm_neg_one Z T φ fun w => (e₁ w).pow k)
        (intersection_update_fsHerm_neg_one Z T L.ln fun w => (e₂ w).pow k) = ∑ _i ∈ ({()} : Finset Unit), A.blk.vol • trM (C.t j).Φ A.tw := by
      rw [Finset.sum_singleton, e, smul_smul, mul_inv_cancel₀ hv, one_smul]
    have h5 := h4 S hSec u₁ u₂ hu₁ hu₂ l₁ l₂ (fun v => (C.t j).va v (chi l₁ v) * (C.t j).vb v (chi l₂ v))
      ((C.t j).arch (Tl l₁) (Tl l₂)) _ _
      (fun v => (hL E a b l₁ l₂ D A).2 v _ _ _ _ _ (ok.ka v) (ok.kb v)) ((hsl φ hφ).2 T fun w => (e₁ w).pow k)
      ((hsl _ hln).2 T fun w => (e₂ w).pow k)
    rw [e', ellLin_holds E a b μ₁ μ₂ Unit _ _ _ _ hr (fun _ _ => ht' j hj), Finset.sum_singleton, hseen, h3,
      Finset.prod_mul_distrib] at h5
    have hval : (C.t j).val (chi l₁) (chi l₂) = (∏ v, (C.t j).va v (chi l₁ v)) * ∏ v, (C.t j).vb v (chi l₂ v) := rfl
    rw [hval, ← inv_mul_cancel_left₀ hv (ellSum2 μ₁ μ₂ (trM (C.t j).Φ A.tw)), h5]
    ring
  rw [Cmb.Φ, Growth.trM_sum, ellLin_holds E a b μ₁ μ₂ _ _ _ _ _ hr ht', Cmb.val, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [one j hj]
  ring
end UpperTheory.Zero.ConvolutionTheory.EB
