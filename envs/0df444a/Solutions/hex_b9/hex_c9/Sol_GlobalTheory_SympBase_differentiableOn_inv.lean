-- Prove2me | solution 1 for GlobalTheory.SympBase.differentiableOn_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:28:17.821786+00:00
-- url     : https://prove2.me/submissions/5cbf46c2-c221-4ad9-9778-f53a80d4dd49

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Theorems.hex_3f.hex_01.Thm_GlobalTheory_SympBase_differentiableOn_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.SympBase
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (f : E → Matrix n n ℂ)
    {s : Set E} (hf : ∀ i j, DifferentiableOn ℂ (fun b => f b i j) s)
    (hu : ∀ b ∈ s, (f b).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun b => (f b)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine DifferentiableOn.mul ((differentiableOn_det f hf).inv hu) ?_
  refine differentiableOn_det (fun b => (f b).updateRow j (Pi.single i 1)) fun k l => ?_
  by_cases h : k = j
  · subst h; simp only [updateRow_self]; exact differentiableOn_const _
  · simp only [updateRow_ne h]; exact hf k l
end GlobalTheory.SympBase
