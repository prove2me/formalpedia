-- Prove2me | solution 2 for GlobalTheory.T.unipotent_coordinates_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:46.070284+00:00
-- url     : https://prove2.me/submissions/6bf2c8ca-6edb-48f8-b92b-df51f39f111f

import Mathlib
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_f1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverseStatement
import Theorems.hex_d5.hex_36.Thm_GlobalTheory_ThK_UnipDom_Inverse_coA_coC_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ u ∈ unip σ W H', coA σ W.J H' u⁻¹ = -coA σ W.J H' u ∧ coC σ W.J H' u⁻¹ = -cA σ (coC σ W.J H' u) := by
  first | exact @GlobalTheory.ThK.UnipDom.Inverse.coA_coC_inv | exact GlobalTheory.ThK.UnipDom.Inverse.coA_coC_inv | (intros; apply GlobalTheory.ThK.UnipDom.Inverse.coA_coC_inv <;> assumption)
end _root_.GlobalTheory.T
