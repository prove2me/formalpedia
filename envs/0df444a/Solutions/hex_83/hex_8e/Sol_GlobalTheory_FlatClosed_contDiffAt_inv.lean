-- Prove2me | solution 1 for GlobalTheory.FlatClosed.contDiffAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:37.305802+00:00
-- url     : https://prove2.me/submissions/1f66a3b2-67db-4217-bf46-ee77efa343e1

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Theorems.hex_0c.hex_d0.Thm_GlobalTheory_FlatClosed_contDiffAt_det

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
open GlobalTheory GlobalTheory.FlatClosed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
namespace GlobalTheory.FlatClosed
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (h : ∀ a b, ContDiffAt ℝ ∞ (fun y => M y a b) x) (h0 : (M x).det ≠ 0) (a b : ι) :
    ContDiffAt ℝ ∞ (fun y => (M y)⁻¹ a b) x := by
  have e : (fun y => (M y)⁻¹ a b) =
      fun y => ((M y).det)⁻¹ * ((M y).updateRow b (Pi.single a 1)).det := by
    funext y
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
  rw [e]
  refine ((contDiffAt_det h).inv h0).mul (contDiffAt_det fun i i' => ?_)
  by_cases hi : i = b
  · subst hi
    simpa using contDiffAt_const
  · simpa [Matrix.updateRow_ne hi] using h i i'
end GlobalTheory.FlatClosed
