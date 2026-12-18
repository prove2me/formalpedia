-- Prove2me | solution 1 for GlobalTheory.ThKSplitEx.splitEx_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:50:55.151654+00:00
-- url     : https://prove2.me/submissions/bffc9ba0-a47e-4b84-8545-e241bd05809f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOneStatement
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_ae.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFundamentalDomainStatement
import Definitions.hex_81.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermHaarVanishStatement
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneRestriction
import Theorems.hex_4b.hex_a1.Thm_GlobalTheory_ThKSplitEx_split2_of
import Theorems.hex_95.hex_5d.Thm_GlobalTheory_ThKSplitEx_two_of_fin
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_40.hex_a7.Thm_GlobalTheory_T_constant_term_fundamental_domain
import Theorems.hex_81.hex_95.Thm_GlobalTheory_T_constant_term_haar_vanish
import Theorems.hex_70.hex_d4.Thm_GlobalTheory_T_constant_term_unipotent_integral
import Theorems.hex_ef.hex_29.Thm_GlobalTheory_T_exists_idele_abs_gt_one
import Theorems.hex_a8.hex_8d.Thm_GlobalTheory_T_exists_levi_element_adapted
import Theorems.hex_87.hex_65.Thm_GlobalTheory_T_theta_lift_left_invariant
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKSplitEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁}
namespace GlobalTheory.ThKSplitEx
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d₁) (H' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → (∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∃ fa fb, GlobalTheory.ThK.Split2 W₁ H' X (G.M.I om Φ) fa fb) ∧ ∀ Φ' ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∃ fa fb, GlobalTheory.ThK.Split2 W₁ H' X (G.M'.I om' Φ') fa fb := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA
  have hlevi := GlobalTheory.T.exists_levi_element_adapted F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA
  have hbig := GlobalTheory.T.exists_idele_abs_gt_one F E
  have hu := GlobalTheory.T.constant_term_unipotent_integral F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA
  have hr := GlobalTheory.T.theta_lift_left_invariant hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA
  have hf := GlobalTheory.T.constant_term_fundamental_domain hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA
  have ht := GlobalTheory.T.constant_term_haar_vanish hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA
  refine ⟨fun Φ hΦ => split2_of hlevi hbig hT.geo.lt (fun μ₀ 𝓕₀ h1 h2 h3 => hu _ (hr.1 Φ hΦ) μ₀ 𝓕₀ h1 h2 h3)
    (fun μ 𝓕 h1 h2 h3 h => ?_), fun Φ hΦ => split2_of hlevi hbig hT.geo.lt
    (fun μ₀ 𝓕₀ h1 h2 h3 => hu _ (hr.2 Φ hΦ) μ₀ 𝓕₀ h1 h2 h3) (fun μ 𝓕 h1 h2 h3 h => ?_)⟩
  · obtain ⟨N, K, χ, c, hχ, he⟩ := hf.1 Φ hΦ μ 𝓕 h1 h2 h3 h
    exact two_of_fin _ _ _ _ (fun i t => ((χ i t : ℂˣ) : ℂ)) c _ he (ht.1 Φ hΦ μ 𝓕 h1 h2 h3 h N K χ c hχ he)
  · obtain ⟨N, K, χ, c, hχ, he⟩ := hf.2 Φ hΦ μ 𝓕 h1 h2 h3 h
    exact two_of_fin _ _ _ _ (fun i t => ((χ i t : ℂˣ) : ℂ)) c _ he (ht.2 Φ hΦ μ 𝓕 h1 h2 h3 h N K χ c hχ he)
end GlobalTheory.ThKSplitEx
