-- Prove2me | solution 1 for GlobalTheory.FibreLinear.rank_of_stack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:13.127606+00:00
-- url     : https://prove2.me/submissions/5f295d6b-89fb-4f25-91e1-ce1db34f9e88

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreLinear
variable {k : Type} [Field k] [TopologicalSpace k]
namespace GlobalTheory.FibreLinear
theorem _root_.solution {ρ e d : ℕ} (Y₁ : Matrix (Fin ρ) (Fin d) k) (Y₂ : Matrix (Fin e) (Fin d) k)
    (h : (stack (Y₁, Y₂)).rank = ρ + e) : Y₁.rank = ρ := by
  have hli : LinearIndependent k (stack (Y₁, Y₂)).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← Matrix.rank_eq_finrank_span_row, h]
  have hli1 : LinearIndependent k Y₁.row := by
    have := hli.comp (fun i : Fin ρ => finSumFinEquiv (Sum.inl i))
      (fun a b hab => Sum.inl_injective (finSumFinEquiv.injective hab))
    convert this using 1
    ext i j
    simp [stack, Matrix.row, Function.comp]
  rw [Matrix.rank_eq_finrank_span_row, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hli1,
    Fintype.card_fin]
end GlobalTheory.FibreLinear
