-- Prove2me | solution 1 for GlobalTheory.CxForm.FormMul.dbarAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:27:25.951058+00:00
-- url     : https://prove2.me/submissions/875c9504-e26b-4140-946f-9c0aaf7d9ccb

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_CxForm_FormMul_sum_mul_leibniz
import Theorems.hex_e7.hex_13.Thm_GlobalTheory_dbar_mul
import Theorems.hex_48.hex_8c.Thm_GlobalTheory_dbar_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.FormMul
variable {n : ℕ}
namespace GlobalTheory.CxForm.FormMul
theorem _root_.solution {v : V n} {F G : V n → Alt n} (hF : ∀ S, DifferentiableAt ℝ (fun x => (bas n).repr (F x) S) v)
    (hG : ∀ S, DifferentiableAt ℝ (fun x => (bas n).repr (G x) S) v) :
    ∃ y : Alt n, dbarAt (fun x => F x * G x) v = dbarAt F v * G v + y * dbarAt G v :=
  sum_mul_leibniz (fun a => Pi.single (.inr a) 1) (fun a f => dbar f v (coordVec a))
    (fun a f hf => by rw [dbar_sum (fun p _ => hf p), ContinuousLinearMap.sum_apply])
    (fun a f g hf hg => dbar_mul hf hg _) (fun a c => by rw [dbar_const]; rfl) hF hG
end GlobalTheory.CxForm.FormMul
