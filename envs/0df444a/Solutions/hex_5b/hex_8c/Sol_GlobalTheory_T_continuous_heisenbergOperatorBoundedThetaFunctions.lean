-- Prove2me | solution 1 for GlobalTheory.T.continuous_heisenbergOperatorBoundedThetaFunctions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:21:53.834957+00:00
-- url     : https://prove2.me/submissions/76239354-88a9-4adf-b79c-ad3f63161288

import Mathlib
import Definitions.hex_01.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeisenbergOperatorBoundedThetaFunction
import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHeisenbergOperatorBoundedThetaFunctionStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (nS nT : ℕ)
    (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (ξ₀ : E) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ), ∀ f : BBF σ JS JT ξ₀ ψ, Continuous fun w => rhoBF σ JS JT ξ₀ ψ hψ w f := by
  first | exact @GlobalTheory.RealWeilF.continuous_rhoBF | exact GlobalTheory.RealWeilF.continuous_rhoBF | (intros; apply GlobalTheory.RealWeilF.continuous_rhoBF <;> assumption)
end _root_.GlobalTheory.T
