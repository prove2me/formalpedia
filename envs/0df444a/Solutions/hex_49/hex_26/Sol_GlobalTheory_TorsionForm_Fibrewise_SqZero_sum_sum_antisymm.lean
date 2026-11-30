-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.SqZero.sum_sum_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:22:36.970825+00:00
-- url     : https://prove2.me/submissions/f65bff8d-366f-4371-a6ee-f8171c0224c6

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise GlobalTheory.TorsionForm.Fibrewise.SqZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise.SqZero
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (T : Fin n → Fin n → M)
    (hT : ∀ i j, T j i = -T i j) : ∑ i, ∑ j, T i j = 0 := by
  have h : ∑ i, ∑ j, T i j = -∑ i, ∑ j, T i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hT i j
  have h2 : (2 : ℂ) • ∑ i, ∑ j, T i j = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  have := congrArg (fun v => (1/2 : ℂ) • v) h2
  simpa [smul_smul] using this
end GlobalTheory.TorsionForm.Fibrewise.SqZero
