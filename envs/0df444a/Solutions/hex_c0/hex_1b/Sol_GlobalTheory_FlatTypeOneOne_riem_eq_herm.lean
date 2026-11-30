-- Prove2me | solution 1 for GlobalTheory.FlatTypeOneOne.riem_eq_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:59.451235+00:00
-- url     : https://prove2.me/submissions/cb1355f2-1575-484d-8570-3c7b496547ec

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
import Theorems.hex_6d.hex_2f.Thm_GlobalTheory_FlatTypeOneOne_herm_im
import Theorems.hex_e7.hex_a1.Thm_GlobalTheory_FlatTypeOneOne_per_re
import Theorems.hex_06.hex_e5.Thm_GlobalTheory_FlatTypeOneOne_per_im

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
theorem _root_.solution {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : GlobalTheory.IsSiegel τ) (x y : Fl g) :
    riem x y = -(herm τ (per τ x) (per τ y)).im := by
  have hu : IsUnit (τ.map Complex.im).det := hτ.2.det_pos.ne'.isUnit
  have hYi : τ.map Complex.im * (τ.map Complex.im)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hiY : (τ.map Complex.im)⁻¹ * τ.map Complex.im = 1 := Matrix.nonsing_inv_mul _ hu
  have hYs : (τ.map Complex.im)ᵀ = τ.map Complex.im := by
    rw [← Matrix.transpose_map, hτ.1.eq]
  have hXs : (τ.map Complex.re)ᵀ = τ.map Complex.re := by
    rw [← Matrix.transpose_map, hτ.1.eq]
  have T2 : ∀ u p' : Fin g → ℝ,
      (u ᵥ* (τ.map Complex.im)⁻¹) ⬝ᵥ (p' ᵥ* τ.map Complex.im) = u ⬝ᵥ p' := by
    intro u p'
    rw [← Matrix.mulVec_transpose (τ.map Complex.im) p', Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hYs, hiY, Matrix.vecMul_one]
  have TX : ∀ p p' : Fin g → ℝ,
      p ⬝ᵥ (p' ᵥ* τ.map Complex.re) = (p ᵥ* τ.map Complex.re) ⬝ᵥ p' := by
    intro p p'
    rw [← Matrix.mulVec_transpose (τ.map Complex.re) p', Matrix.dotProduct_mulVec, hXs]
  rw [herm_im, per_re, per_re, per_im, per_im, T2, Matrix.vecMul_vecMul, hYi, Matrix.vecMul_one,
    dotProduct_add, add_dotProduct, TX]
  simp only [riem, dotProduct, Finset.sum_sub_distrib]
  ring
end GlobalTheory.FlatTypeOneOne
