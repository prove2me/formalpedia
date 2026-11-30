-- Prove2me | solution 1 for GlobalTheory.T.dbarAdjF_dbarAdjF_eq_zero_of_d10_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:13:16.268711+00:00
-- url     : https://prove2.me/submissions/892ab552-01a3-4185-8082-68c6c5139121

import Mathlib
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_6e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetricStatement
import Theorems.hex_cc.hex_69.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_dbarAdjF_dbarAdjF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hf1 : ∀ v, Differentiable ℝ (fun z => d10 f z v)) (hψ1 : ∀ v, Differentiable ℝ (fun z => d10 ψ z v))
    (hsf : ∀ z v w, d10 (fun z' => d10 f z' v) z w = d10 (fun z' => d10 f z' w) z v)
    (hsψ : ∀ z v w, d10 (fun z' => d10 ψ z' v) z w = d10 (fun z' => d10 ψ z' w) z v)
    (z : Fin g → ℂ), dbarAdjF G ψ (dbarAdjF G ψ f) z = 0 := by
  first | exact @GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.dbarAdjF_dbarAdjF | exact GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.dbarAdjF_dbarAdjF | (intros; apply GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.dbarAdjF_dbarAdjF <;> assumption)
end _root_.GlobalTheory.T
