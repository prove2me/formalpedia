-- Prove2me | solution 1 for Auto.aux_doublyCancellativeLift_eq_sum_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:56:48.968946+00:00
-- url     : https://prove2.me/submissions/ddadb27f-7c73-4bd2-969e-1ce273947ba9

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_61.hex_48.Thm_Auto_aux_singlyCancellativeLift_eq_sum_monotonicity
public import Theorems.hex_09.hex_ff.Thm_Auto_aux_doublyCancellativeLift_eq_singlyCancellativeLift


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ) :
    doublyCancellativeLift (k + 1) J (by omega) rho phi = fun u =>
      ∑ j, monotonicityKernel k (fun v => |rho j v|) (phi j) u := by
  calc
    doublyCancellativeLift (k + 1) J (by omega) rho phi =
        singlyCancellativeLift k J rho phi :=
      aux_doublyCancellativeLift_eq_singlyCancellativeLift k J rho phi
    _ = fun u => ∑ j, monotonicityKernel k (fun v => |rho j v|) (phi j) u :=
      aux_singlyCancellativeLift_eq_sum_monotonicity k J rho phi
end Auto
