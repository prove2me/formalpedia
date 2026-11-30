-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.fderiv_fibre_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:41.84017+00:00
-- url     : https://prove2.me/submissions/c90ab153-5441-42ca-8b88-44b7e19ef12a

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator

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
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {φ : Pt E g → W} {b : E} {z : Fin g → ℂ}
    (hφ : DifferentiableAt ℝ φ (b, z)) (v : Fin g → ℂ) :
    fderiv ℝ (fun z' => φ (b, z')) z v = fderiv ℝ φ (b, z) ((0 : E), v) := by
  have : HasFDerivAt (fun z' => φ (b, z'))
      ((fderiv ℝ φ (b, z)).comp (ContinuousLinearMap.inr ℝ E (Fin g → ℂ))) z :=
    hφ.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)
  rw [this.fderiv]; rfl
end GlobalTheory.TorsionForm.FlatAcyc
