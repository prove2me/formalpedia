-- Prove2me | solution 1 for GlobalTheory.flatOf_per_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:23:04.444797+00:00
-- url     : https://prove2.me/submissions/7fdd9d7d-7d85-40da-a453-bf0665924dcf

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodTorusFlatCoordsInverse
import Theorems.hex_e1.hex_d8.Thm_GlobalTheory_flatcoord_re_vecMul
import Theorems.hex_58.hex_42.Thm_GlobalTheory_flatcoord_im_vecMul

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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (h : (τ.map Complex.im).PosDef) :
    (∀ x, flatOf τ (per τ x) = x) ∧ ∀ z, per τ (flatOf τ z) = z := by
  have hu : IsUnit (τ.map Complex.im).det := h.det_pos.ne'.isUnit
  constructor
  · intro x
    have him : (fun i => (per τ x i).im) = (fun i => x (Sum.inl i)) ᵥ* τ.map Complex.im := by
      funext i; simp [per, flatcoord_im_vecMul]
    have hre : (fun i => (per τ x i).re) = (fun i => x (Sum.inl i)) ᵥ* τ.map Complex.re +
        fun i => x (Sum.inr i) := by
      funext i; simp [per, flatcoord_re_vecMul]
    have hp : (fun i => (per τ x i).im) ᵥ* (τ.map Complex.im)⁻¹ = fun i => x (Sum.inl i) := by
      rw [him, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
    funext k
    rcases k with i | i
    · simp only [flatOf, Sum.elim_inl, hp]
    · simp only [flatOf, Sum.elim_inr, hp, hre]
      simp
  · intro z
    set p := (fun i => (z i).im) ᵥ* (τ.map Complex.im)⁻¹ with hpdef
    have hp : p ᵥ* τ.map Complex.im = fun i => (z i).im := by
      rw [hpdef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    funext i
    apply Complex.ext
    · have := flatcoord_re_vecMul p τ i
      simp only [per, flatOf, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Complex.add_re,
        Complex.ofReal_re, ← hpdef, this, Pi.sub_apply]
      ring
    · have := flatcoord_im_vecMul p τ i
      simp only [per, flatOf, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Complex.add_im,
        Complex.ofReal_im, ← hpdef, this, hp]
      simp
end GlobalTheory
