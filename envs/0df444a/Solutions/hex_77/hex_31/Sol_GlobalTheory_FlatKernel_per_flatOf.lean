-- Prove2me | solution 1 for GlobalTheory.FlatKernel.per_flatOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:00.997376+00:00
-- url     : https://prove2.me/submissions/ec0fde0b-b451-4317-a894-1648a5766cc7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Theorems.hex_bf.hex_8e.Thm_GlobalTheory_FlatKernel_per_im
import Theorems.hex_f6.hex_c8.Thm_GlobalTheory_FlatKernel_per_re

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
open GlobalTheory GlobalTheory.FlatKernel
variable {g : ℕ}
namespace GlobalTheory.FlatKernel
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (τ.map Complex.im).det)
    (z : Fin g → ℂ) : per τ (flatOf τ z) = z := by
  have hp : (fun i => flatOf τ z (Sum.inl i)) =
      (fun i => (z i).im) ᵥ* (τ.map Complex.im)⁻¹ := rfl
  have hq : (fun i => flatOf τ z (Sum.inr i)) = (fun i => (z i).re) -
      ((fun i => (z i).im) ᵥ* (τ.map Complex.im)⁻¹) ᵥ* τ.map Complex.re := rfl
  ext i
  apply Complex.ext
  · rw [show (per τ (flatOf τ z) i).re = _ from congrFun (per_re τ (flatOf τ z)) i, hp, hq]
    simp
  · rw [show (per τ (flatOf τ z) i).im = _ from congrFun (per_im τ (flatOf τ z)) i, hp,
      Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h, Matrix.vecMul_one]
end GlobalTheory.FlatKernel
