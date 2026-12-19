-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.sliceCap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:06:51.167043+00:00
-- url     : https://prove2.me/submissions/2ac1906e-cb24-4e8c-ba21-9a1bd3dbc556

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_GoodSmul
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_07.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceCapR
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceCap
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_47.hex_6e.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_Eop_commute_blocks
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_capR_commute_capS
import Theorems.hex_43.hex_5e.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_cap_levi
import Theorems.hex_40.hex_ad.Thm_GlobalTheory_CompanionTheory_CTFin_CapFactor_qdet_mem
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_37.hex_25.Thm_GlobalTheory_LeviHC_MidBlock_qdet_mem
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_66.hex_53.Thm_UpperTheory_ConvolutionTheory_BW_ctOps
import Theorems.hex_22.hex_f4.Thm_UpperTheory_ConvolutionTheory_BW_sliceCapR
import Theorems.hex_82.hex_52.Thm_UpperTheory_ConvolutionTheory_BW_umgOps
import Theorems.hex_bb.hex_b9.Thm_UpperTheory_V_Cm_commute_genC
import Theorems.hex_19.hex_29.Thm_UpperTheory_V_Cm_uC_capC
import Theorems.hex_e1.hex_87.Thm_UpperTheory_V_Cm_uC_genC
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.V.Cm
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
private theorem ex_capR (r s : ℕ) (τ : E →+* ℂ) (u : ℂ) : ∃ x, uC E (r + s) x = capR r s τ u :=
  CapFactor.qdet_mem (uC E (r + s)).range _ (fun _ _ => ⟨_, uC_genC τ _ _⟩) _
private theorem ex_capS (r s : ℕ) (τ : E →+* ℂ) (u : ℂ) : ∃ x, uC E (r + s) x = capS r s τ u :=
  CapFactor.qdet_mem (uC E (r + s)).range _ (fun _ _ => ⟨_, uC_genC τ _ _⟩) _
private theorem casimir_commute (r s : ℕ) (τ : E →+* ℂ) (u : ℂ) : Commute (j1 E r s) (capS r s τ u) := by
  have h2 : capS r s τ u ∈ Subalgebra.centralizer ℂ {j1 E r s} := by
    refine CapFactor.qdet_mem _ _ (fun k l => ?_) _
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    refine Commute.eq ?_
    unfold j1
    refine Commute.smul_left (Commute.sum_left _ _ _ fun σ _ => Commute.sum_left _ _ _ fun i _ => ?_) _
    by_cases h : σ = τ
    · subst h
      exact CapFactor.Eop_commute_blocks r s σ i i k l
    · rw [← uC_genC, ← uC_genC]
      exact (commute_genC h _ _ _ _).map _
  exact (Subalgebra.mem_centralizer_iff ℂ).1 h2 _ rfl
end UpperTheory.ConvolutionTheory.BW
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.V.Cm
open UpperTheory.ConvolutionTheory.BW
namespace UpperTheory.ConvolutionTheory.BW
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E], UpperTheory.ConvolutionTheory.BW.SliceCap E := by
  intro E _ _ _ S r s b t φ τ u hφ
  obtain ⟨F, hF, hN, -, hu⟩ := ctOps E r s φ hφ
  obtain ⟨x, hx⟩ := ex_capR r s τ (u - (s : ℂ) / 2)
  obtain ⟨y, hy⟩ := ex_capS r s τ (u + (r : ℂ) / 2)
  have h1 : slice b.f.1 t (cap τ u φ).1 =
      slice b.f.1 t (capR r s τ (u - (s : ℂ) / 2) (capS r s τ (u + (r : ℂ) / 2) φ)).1 := by
    funext m
    unfold slice
    congr 1
    funext z
    congr 1
    have e1 := hu (capC τ u)
    have e2 := hu (y * x)
    rw [uC_capC] at e1
    rw [map_mul, hx, hy] at e2
    have e3 : capR r s τ (u - (s : ℂ) / 2) (capS r s τ (u + (r : ℂ) / 2) φ) =
        (capS r s τ (u + (r : ℂ) / 2) * capR r s τ (u - (s : ℂ) / 2)) φ := by
      rw [← (CapFactor.capR_commute_capS r s τ _ _).eq]; rfl
    rw [← e1, e3, ← e2]
    exact CapFactor.cap_levi E r s τ u F hN _
  have hU : Umg (capS r s τ (u + (r : ℂ) / 2) φ) := by
    rw [← hy]; exact ((umgOps E (r + s)).2 φ hφ).2.2.2.1 y
  rw [h1, sliceCapR E S r s b t _ τ _ hU]
  congr 2
  have hc : Commute (Polynomial.aeval (j1 E r s) (∏ i, (Polynomial.X + Polynomial.C (u - (s : ℂ) / 2 + b.Λ τ i))))
      (capS r s τ (u + (r : ℂ) / 2)) := by
    generalize (∏ i, (Polynomial.X + Polynomial.C (u - (s : ℂ) / 2 + b.Λ τ i))) = p
    rw [Polynomial.aeval_eq_sum_range]
    exact Commute.sum_left _ _ _ fun i _ => ((casimir_commute r s τ _).pow_left i).smul_left _
  exact LinearMap.congr_fun hc.eq φ
end UpperTheory.ConvolutionTheory.BW
