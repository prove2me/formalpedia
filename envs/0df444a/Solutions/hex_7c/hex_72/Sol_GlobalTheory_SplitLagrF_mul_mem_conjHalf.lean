-- Prove2me | solution 1 for GlobalTheory.SplitLagrF.mul_mem_conjHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:15.409884+00:00
-- url     : https://prove2.me/submissions/f7458b8c-8cf1-445e-bc91-d71e43a86fdf

import Mathlib
import Definitions.hex_1c.hex_75.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SetIntegralAddRight
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Definitions.hex_c0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralNeZeroOfCocompact
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf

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
theorem _root_.solution {m : ℕ} {e : AEF F E} (M : Matrix (Fin m) (Fin nT) (AEF F E)) {y : WOF F E nS nT}
    (hy : y ∈ conjHalf σ e nS nT) : (M * y : WOF F E nS m) ∈ conjHalf σ e nS m := fun i j => by
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, hy k j]
end GlobalTheory.SplitLagrF
