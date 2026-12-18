-- Prove2me | solution 1 for GlobalTheory.T.adapted_model_functional_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:33:52.45548+00:00
-- url     : https://prove2.me/submissions/c4808680-bbfb-40b5-bd88-70e858eb1a52

import Mathlib
import Definitions.hex_8d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelFunctionalEval
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_de.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelFunctionalEvalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f0.hex_c9.Thm_GlobalTheory_ThK_EvZeroOnto_infRel_onto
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ r s r' s' i₀ i₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (M : Model σ X W)
    (M₁ : Model σ X W₁), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → M.IsGood B.ψ → H'.IsAdapted σ B W W₁ i₀ i₁ →
    M₁.IsGood B.ψ → ∀ T : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d₁), T ≠ 0 →
    GlobalTheory.ThK.EvUniq.InfRel B M M₁ H' T → Function.Surjective T := by
  first | exact @GlobalTheory.ThK.EvZeroOnto.infRel_onto | exact GlobalTheory.ThK.EvZeroOnto.infRel_onto | (intros; apply GlobalTheory.ThK.EvZeroOnto.infRel_onto <;> assumption)
end _root_.GlobalTheory.T
