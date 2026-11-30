-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.PerCoc.polySlash_polySlash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:54:44.816099+00:00
-- url     : https://prove2.me/submissions/69c82d7f-e1cb-4a90-a5fa-c524b4599438

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEq
import Theorems.hex_32.hex_10.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_polySlash_apply
import Theorems.hex_e4.hex_81.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_polySlash_eq_aeval
import Theorems.hex_a6.hex_88.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_homogenize_slP
import Theorems.hex_d9.hex_d2.Thm_GlobalTheory_EichlerChange_polySlash_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.PerCoc
namespace GlobalTheory.HeckeFamilyMatrices.PerCoc
theorem _root_.solution (w : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) :
    slP w h (slP w g p) = slP w (g * h) p := by
  rw [polySlash_eq_aeval w h, homogenize_slP, polySlash_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← C_eq_algebraMap, smul_eq_C_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add,
      Int.cast_mul]
  congr 3 <;> ring
end GlobalTheory.HeckeFamilyMatrices.PerCoc
