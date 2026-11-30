-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianHoloComp_full_00c41c30c8a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:11:22.8984+00:00
-- url     : https://prove2.me/submissions/fdfff791-5ebd-4e72-90ad-e5fdf6c0bc10

import Mathlib
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_98.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PLaplacianHoloComp
import Theorems.hex_31.hex_26.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fderiv_fderiv_comp_holo_apply_b0c0455c3ab7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open InnerProductSpace Laplacian Filter Topology
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace LaplacianHoloComp
theorem _root_.solution : LaplacianHoloComp.Statement := by
  intro φ T t hφ hT
  have hsymm := hφ.isSymmSndFDerivAt (by simp)
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_comp_holo_apply φ T t hφ hT, fderiv_fderiv_comp_holo_apply φ T t hφ hT]
  set D := fderiv ℝ (fderiv ℝ φ) (T t)
  set w := deriv T t
  have hcancel : fderiv ℝ φ (T t) (deriv (deriv T) t * 1 * 1) +
      fderiv ℝ φ (T t) (deriv (deriv T) t * Complex.I * Complex.I) = 0 := by
    rw [← map_add]
    have : deriv (deriv T) t * 1 * 1 + deriv (deriv T) t * Complex.I * Complex.I = 0 := by
      rw [mul_assoc _ Complex.I, Complex.I_mul_I]; ring
    rw [this, map_zero]
  have hw : w * 1 = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hwI : w * Complex.I = (-w.im : ℝ) • (1 : ℂ) + (w.re : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hs : D 1 Complex.I = D Complex.I 1 := hsymm 1 Complex.I
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hw, hwI, hn]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  linear_combination hcancel + (w.re * w.im - w.im * w.re) * hs
end LaplacianHoloComp
end GroundTheory.Heights₂.Heights.LowerBoundFree
