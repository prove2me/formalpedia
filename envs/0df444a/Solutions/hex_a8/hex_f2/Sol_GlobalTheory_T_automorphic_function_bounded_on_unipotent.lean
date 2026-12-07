-- Prove2me | solution 1 for GlobalTheory.T.automorphic_function_bounded_on_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:47.57859+00:00
-- url     : https://prove2.me/submissions/5889805e-6544-4c15-9ef0-a97e6b582e89

import Mathlib
import Definitions.hex_f8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionBoundedOnUnipotent
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionBoundedOnUnipotentStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e5.hex_f2.Thm_GlobalTheory_ThK_UnipBound_bounded_on_unip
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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r s : ℕ), B.IsGood σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ f : UA σ W.J → ℂ, Continuous f → (∀ γ ∈ ratU σ W.J, ∀ h, f (γ * h) = f h) → ∀ h, ∃ C : ℝ, ∀ u ∈ unip σ W H', ‖f (u * h)‖ ≤ C := by
  first | exact @GlobalTheory.ThK.UnipBound.bounded_on_unip | exact GlobalTheory.ThK.UnipBound.bounded_on_unip | (intros; apply GlobalTheory.ThK.UnipBound.bounded_on_unip <;> assumption)
end _root_.GlobalTheory.T
