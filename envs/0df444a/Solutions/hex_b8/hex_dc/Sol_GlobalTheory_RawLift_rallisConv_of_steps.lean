-- Prove2me | solution 1 for GlobalTheory.RawLift.rallisConv_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:45.469013+00:00
-- url     : https://prove2.me/submissions/d8100e3f-7600-48af-8dc1-e7ce4fc86854

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagFrameIsLagFrame
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisInnerProductKernelIdentityStatement
import Definitions.hex_07.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilSumDoubleIntegralExchangeCuspFormsStatement
import Definitions.hex_54.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangianGraphsSumEqMatrixCoeffIntegralStatement
import Definitions.hex_41.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisNonGraphLagrangianSumEqZeroCuspidalStatement
import Definitions.hex_1f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousLagTerm
import Definitions.hex_a4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisConvOfSteps
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_cc.hex_65.Thm_GlobalTheory_RawLift_TermCont_continuous_lagTerm
import Theorems.hex_87.hex_59.Thm_GlobalTheory_RawLift_lagFrame_isLagFrame
import Theorems.hex_e9.hex_bd.Thm_GlobalTheory_T_lagrangianGraphs_sum_eq_matrixCoeff_integral
import Theorems.hex_9e.hex_14.Thm_GlobalTheory_T_rallis_inner_product_kernel_identity
import Theorems.hex_7a.hex_2d.Thm_GlobalTheory_T_rallis_nonGraphLagrangian_sum_eq_zero_cuspidal
import Theorems.hex_99.hex_a8.Thm_GlobalTheory_T_siegelWeilSum_doubleIntegral_exchange_cuspForms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RawLift
namespace GlobalTheory.RawLift
theorem _root_.solution : ∀ D : D7, SWPair D → EisAbs D → KerAbs D → TermMove D → TermInv D → CuspKill D → RallisConv D := by
  intro D hSW hEis hKer hMove hInv hKill θ ψ V W χV χW om hθ hω hsig hpos hbig νV 𝓗 νW 𝓖 μ 𝓕 hνV h𝓗 hνW h𝓖
    hμ h𝓕 h1 f₁ f₂ φ₁ φ₂ hf₁ hf₂ hφ₁ hc₁ hφ₂ hc₂
  have hS : SWSetup ψ V W χV χW om νV 𝓗 νW 𝓖 μ 𝓕 (lagFrame W) :=
    { weil := hω, sigOK := hsig, pos := hpos, big := hbig, haarV := hνV, fdV := h𝓗, haarW := hνW, fdW := h𝓖,
      covol := ⟨hμ, h𝓕, h1⟩, frame := lagFrame_isLagFrame W }
  obtain ⟨K1, K2, K3⟩ := GlobalTheory.T.rallis_inner_product_kernel_identity D hKer hSW ψ V W χV χW om νV 𝓗 νW 𝓖 μ 𝓕 _ hS θ hθ f₁ f₂ φ₁ φ₂ hf₁ hf₂ hφ₁ hc₁
    hφ₂ hc₂
  obtain ⟨-, E2, E3⟩ := GlobalTheory.T.siegelWeilSum_doubleIntegral_exchange_cuspForms D hEis ψ V W χV χW om νV 𝓗 νW 𝓖 μ 𝓕 _ hS θ hθ f₁ f₂ φ₁ φ₂ hf₁ hf₂ hφ₁ hc₁ hφ₂ hc₂
  obtain ⟨G1, G2⟩ := GlobalTheory.T.lagrangianGraphs_sum_eq_matrixCoeff_integral D hEis hMove ψ V W χV χW om νV 𝓗 νW 𝓖 μ 𝓕 _ hS θ hθ f₁ f₂ φ₁ φ₂ hf₁ hf₂ hφ₁ hc₁
    hφ₂ hc₂
  have N := GlobalTheory.T.rallis_nonGraphLagrangian_sum_eq_zero_cuspidal D hEis hMove hInv hKill (GlobalTheory.RawLift.TermCont.continuous_lagTerm D) ψ V W χV χW om νV 𝓗 νW 𝓖 μ 𝓕 _ hS θ hθ f₁ f₂ φ₁ φ₂ hf₁ hf₂
    hφ₁ hc₁ hφ₂ hc₂
  refine ⟨K1, K2, G1, ?_⟩
  rw [K3, E3, ← E2.tsum_subtype_add_tsum_subtype_compl {Y : Lag W | Y.1.comap (LinearMap.inl D.host.E _ _) = ⊥}]
  erw [N, add_zero]
  rw [← G2]
  rfl
end GlobalTheory.RawLift
