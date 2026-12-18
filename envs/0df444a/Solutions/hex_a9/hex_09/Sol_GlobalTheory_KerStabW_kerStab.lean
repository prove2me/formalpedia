-- Prove2me | solution 1 for GlobalTheory.KerStabW.kerStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T04:00:15.518035+00:00
-- url     : https://prove2.me/submissions/1da099b0-2131-4158-977f-1f55e0bf2a86

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_ed.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponentsStatement
import Definitions.hex_2c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleNonarchimedeanComponentsStatement
import Definitions.hex_d9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleGlobalProductFormulaStatement
import Definitions.hex_db.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleUnramifiedTestVectorStatement
import Definitions.hex_98.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalIntegralNonzeroStatement
import Definitions.hex_08.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleBaseAdditiveCharacter
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_7a.hex_97.Thm_GlobalTheory_T_matched_triple_archimedean_components
import Theorems.hex_70.hex_7e.Thm_GlobalTheory_T_matched_triple_local_integral_nonzero
import Theorems.hex_d2.hex_d7.Thm_GlobalTheory_T_matched_triple_nonarchimedean_components
import Theorems.hex_4a.hex_c8.Thm_GlobalTheory_T_matched_triple_unramified_test_vector
import Theorems.hex_2c.hex_80.Thm_GlobalTheory_T_om_kInf_mem_polData_of_isMatched
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.KerStabW
namespace GlobalTheory.KerStabW
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → GlobalTheory.ThetaFac.WStable B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) (Submodule.span ℂ {Ψ | Ψ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁ ∧ G.M'.I om' Ψ = 0}) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM
  have hI : ∀ (h : UA σ G.W.J) (Ψ : Fn F a' (a + a')) (h₀ : UA σ G.W.J),
      G.M'.I om' (om' (1, h) Ψ) h₀ = G.M'.I om' Ψ (h₀ * h) := by
    intro h Ψ h₀
    unfold Model.I theta
    congr 1
    funext g
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one]
  have key : ∀ h : UA σ G.W.J, (∀ Ψ ∈ PolData B G.M', om' (1, h) Ψ ∈ PolData B G.M') →
      (∀ Ψ ∈ G.M'.So B.ψ B.τ₁, om' (1, h) Ψ ∈ G.M'.So B.ψ B.τ₁) →
      ∀ Φ ∈ Submodule.span ℂ {Ψ | Ψ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁ ∧ G.M'.I om' Ψ = 0},
        om' (1, h) Φ ∈ Submodule.span ℂ {Ψ | Ψ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁ ∧ G.M'.I om' Ψ = 0} := by
    intro h hP hS Φ hΦ
    have hle : Submodule.span ℂ {Ψ | Ψ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁ ∧ G.M'.I om' Ψ = 0} ≤
        (Submodule.span ℂ {Ψ | Ψ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁ ∧ G.M'.I om' Ψ = 0}).comap (om' (1, h)) := by
      refine Submodule.span_le.2 ?_
      rintro Ψ ⟨⟨hΨP, hΨS⟩, hΨI⟩
      refine Submodule.subset_span ⟨⟨hP Ψ hΨP, hS Ψ hΨS⟩, ?_⟩
      funext h₀
      rw [hI, hΨI]
      rfl
    exact hle hΦ
  refine ⟨?_, ?_, ?_⟩
  · intro v h hh Φ hΦ
    exact key h (GlobalTheory.T.matched_triple_archimedean_components hKP F E σ B a a' G X om om' R Rf hM v h hh)
      (GlobalTheory.T.matched_triple_nonarchimedean_components hKP F E σ B a a' G X om om' R Rf hM v h hh) Φ hΦ
  · intro γ hγ Φ hΦ Φ₁ hΦ₁ hd
    exact Submodule.subset_span ⟨hΦ₁, GlobalTheory.T.matched_triple_local_integral_nonzero hKP F E σ B a a' G X om om' R Rf hM γ hγ Φ hΦ Φ₁ hΦ₁ hd⟩
  · intro k hk Φ hΦ
    exact key k (GlobalTheory.T.om_kInf_mem_polData_of_isMatched hKP F E σ B a a' G X om om' R Rf hM k hk)
      (GlobalTheory.T.matched_triple_unramified_test_vector hKP F E σ B a a' G X om om' R Rf hM k hk) Φ hΦ
end GlobalTheory.KerStabW
