-- Prove2me | solution 1 for Auto.aux_singlyCancellativeLift_eq_sum_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:25:45.93613+00:00
-- url     : https://prove2.me/submissions/dba6aa82-60c2-49f2-8c95-b52d16a683cc

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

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
    singlyCancellativeLift k J rho phi = fun u =>
      ∑ j, monotonicityKernel k (fun v => |rho j v|) (phi j) u := by
  funext u
  unfold singlyCancellativeLift monotonicityKernel positivityKernel
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [] with q
  congr 3
  congr 1
  apply Prod.ext
  · funext a
    simp [eraseVector]
  · rfl
end Auto
