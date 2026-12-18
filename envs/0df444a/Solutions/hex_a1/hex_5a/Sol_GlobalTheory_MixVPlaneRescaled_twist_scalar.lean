-- Prove2me | solution 1 for GlobalTheory.MixVPlaneRescaled.twist_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T00:12:47.286222+00:00
-- url     : https://prove2.me/submissions/aa842b98-0f13-4c41-8da1-24ef47352852

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_d6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleSeesawIdentityStatement
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleSeesaw
import Theorems.hex_79.hex_e0.Thm_GlobalTheory_MixVPlaneRescaled_twist_heis_inv
import Theorems.hex_8e.hex_04.Thm_GlobalTheory_MixVPlaneRescaled_proj_adm
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_75.hex_2a.Thm_GlobalTheory_T_config_b_triple_seesaw_identity
import Theorems.hex_62.hex_e2.Thm_GlobalTheory_T_eigen_intertwiner_good_models
import Theorems.hex_55.hex_91.Thm_GlobalTheory_ThK_Check_isPair_of_isTriple
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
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
open GlobalTheory GlobalTheory.MixVPlaneRescaled
namespace GlobalTheory.MixVPlaneRescaled
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (V₂ : Spc F E a) (n₁ : ℕ) (X₁ : Spc F E n₁) (H₀ : Plane E a n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ G₁.W) (e₂ : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F n₁ (a + b)), (reS G.V V₂).IsHerm σ B (a - G.p) G.p → H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁ → M₂.IsGood B.ψ → IsEv B G.M M₂ H₀.ι H'.ι (isoA H₀ H') e₂ →
    ∀ (k : UA σ G.V.J) (c : AE F E), mat k *ᵥ incV F H₀.x = c • incV F H₀.x →
    (∀ z : Fin n₁ → AE F E, ∃ d : AE F E, mat k *ᵥ (incM F H₀.ι *ᵥ z) = incM F H₀.ι *ᵥ z + d • incV F H₀.x) →
    ∃ s : ℂ, ∀ Ψ ∈ schA F (Fin a × Fin (a + (b + 2))), e₂ (om (k, 1) Ψ) = s • e₂ Ψ := by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' om₁ om₁' hT hT₁ V₂ n₁ X₁ H₀ j₀ j₁ M₂ e₂ hV₂ hH₀ hM₂ he k c hx hι
  have hP := (GlobalTheory.ThK.Check.isPair_of_isTriple hT).1
  have hS := IsUWeilPair.isUSplitting hP.weil
  obtain ⟨h1, h2⟩ := twist_heis_inv F E σ B a (b + 2) G X om om' hT V₂ n₁ (a + b) X₁ G₁.W H₀ H' j₀ j₁ M₂ e₂ hH₀ he k c hx hι
  refine GlobalTheory.T.config_b_triple_seesaw_identity hKP F E σ B a b G G₁ H H' hC X om om' om₁ om₁' hT hT₁ V₂ n₁ X₁ H₀ j₀ j₁ M₂ e₂ hV₂ hH₀ hM₂ he
    (e₂ ∘ₗ om (k, 1)) h1 h2 fun y => ?_
  have := hS.adm (k, 1) _ (GlobalTheory.T.eigen_intertwiner_good_models F E σ B _ _ _ _ G.V G.W X₁ G₁.W G.M M₂ H₀.ι H'.ι _ e₂ hP.good hM₂ he _
    (proj_adm F _ y))
  rwa [LinearMap.comp_assoc] at this
end GlobalTheory.MixVPlaneRescaled
