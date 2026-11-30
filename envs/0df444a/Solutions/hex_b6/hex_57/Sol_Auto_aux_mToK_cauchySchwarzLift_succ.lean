-- Prove2me | solution 1 for Auto.aux_mToK_cauchySchwarzLift_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:14:14.027837+00:00
-- url     : https://prove2.me/submissions/80bc9799-4c15-41bf-8ed3-312760047c7d

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_d4.hex_a9.Thm_Auto_positivityM_memW0
public import Theorems.hex_92.hex_7c.Thm_Auto_aux_mToK_tensorSquareExtension_eq_positivity_last
public import Theorems.hex_f5.hex_1b.Thm_Auto_aux_mToK_abs_nonnegative
public import Theorems.hex_61.hex_48.Thm_Auto_aux_singlyCancellativeLift_eq_sum_monotonicity
public import Theorems.hex_d3.hex_a0.Thm_Auto_aux_cauchySchwarzLift_eq_sum_tensorSquareExtension
public import Theorems.hex_7a.hex_62.Thm_Auto_aux_mToK_finset_sum
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (d J : ℕ) (rho : Fin J → MKernel (d + 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    mToK (d + 1 + 1) (by omega) (cauchySchwarzLift rho phi) =
      singlyCancellativeLift (d + 1) J
        (fun j => mToK (d + 1) (by omega) (fun y => |rho j y|)) phi := by
  have hSummand (j : Fin J) :
      MemW0 (tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1))
        (fun y => |rho j y|) (phi j)) := by
    exact positivityM_memW0 (d + 1 + 1) (d + 1 + 1) (by omega) le_rfl
      (Fin.last (d + 1)) (fun y => |rho j y|) (aux_memW0_abs (hrho j))
      (fun y => abs_nonneg _) (phi j) (hphi j)
  rw [aux_cauchySchwarzLift_eq_sum_tensorSquareExtension (d + 1) J rho phi]
  rw [aux_mToK_finset_sum (d + 1 + 1) J (by omega)
    (fun j => tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1))
      (fun y => |rho j y|) (phi j)) hSummand]
  rw [aux_singlyCancellativeLift_eq_sum_monotonicity]
  have hKabs_nonneg (j : Fin J) (v : RealVector (d + 1) × ℝ) :
      0 ≤ mToK (d + 1) (by omega) (fun y => |rho j y|) v :=
    aux_mToK_abs_nonnegative (d + 1) (by omega) (rho j) v
  have habs (j : Fin J) :
      (fun v => |mToK (d + 1) (by omega) (fun y => |rho j y|) v|) =
        fun v => mToK (d + 1) (by omega) (fun y => |rho j y|) v := by
    funext v
    exact abs_of_nonneg (hKabs_nonneg j v)
  simp_rw [habs]
  funext z
  apply Finset.sum_congr rfl
  intro j _
  change mToK (d + 1 + 1) (by omega)
      (tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1))
        (fun y => |rho j y|) (phi j)) z =
    positivityKernel (d + 1) (mToK (d + 1) (by omega) (fun y => |rho j y|))
      (phi j) (Fin.last (d + 1)) z
  exact congrFun
    (aux_mToK_tensorSquareExtension_eq_positivity_last d
      (fun y => |rho j y|) (aux_memW0_abs (hrho j)) (phi j) (hphi j)) z
end Auto
