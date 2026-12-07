-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.prof_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:41.841636+00:00
-- url     : https://prove2.me/submissions/427f04c5-6fea-422a-8b69-de073300f491

import Mathlib
import Definitions.hex_1c.hex_75.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SetIntegralAddRight
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Definitions.hex_c0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralNeZeroOfCocompact
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf
import Theorems.hex_09.hex_06.Thm_GlobalTheory_SplitInvFormF_heisOF_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}
  {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.SplitLagrF
theorem _root_.solution (ν : Measure (WOF F E nS nT)) (𝓕 : Set (WOF F E nS nT)) (f : WOF F E nS (nT + nT) → ℂ) :
    prof σ JS JT ξ₀ ψ ν 𝓕 f 0 = GlobalTheory.LagrTheta.lagrInt ν 𝓕 (dC F E nT) f := by
  unfold prof
  rw [Matrix.mul_zero, heisOF_zero]
end GlobalTheory.SplitLagrF
