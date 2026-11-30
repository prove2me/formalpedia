-- Prove2me | solution 1 for GlobalTheory.FlatTypeOneOne.herm_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:08.322209+00:00
-- url     : https://prove2.me/submissions/1bda74c5-87ab-46de-aba8-21d2326ca97f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne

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
open GlobalTheory GlobalTheory.FlatTypeOneOne
namespace GlobalTheory.FlatTypeOneOne
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (herm τ v w).im = ((fun i => (v i).im) ᵥ* (τ.map Complex.im)⁻¹) ⬝ᵥ (fun i => (w i).re) -
      ((fun i => (v i).re) ᵥ* (τ.map Complex.im)⁻¹) ⬝ᵥ (fun i => (w i).im) := by
  simp only [herm, dotProduct, Matrix.vecMul, Finset.sum_mul, Complex.im_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re, Complex.mul_im]
  ring
end GlobalTheory.FlatTypeOneOne
