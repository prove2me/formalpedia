-- Prove2me | solution 1 for GlobalTheory.T.levi_element_composition_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:51.596249+00:00
-- url     : https://prove2.me/submissions/5fb530c2-af36-4aa0-919c-89a256e038ba

import Mathlib
import Definitions.hex_d7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementCompositionRule
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementCompositionRuleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5b.hex_75.Thm_GlobalTheory_LeviMulAdapted_levi_mul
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ (t u : (AE F E)ˣ) (a c d : UA σ X.J),
    IsLevi (W₁ := X₁) H t 1 a → IsLevi (W₁ := X₁) H u 1 c → IsLevi (W₁ := X₁) H (t * u) 1 d → a * c = d := by
  first | exact @GlobalTheory.LeviMulAdapted.levi_mul | exact GlobalTheory.LeviMulAdapted.levi_mul | (intros; apply GlobalTheory.LeviMulAdapted.levi_mul <;> assumption)
end _root_.GlobalTheory.T
