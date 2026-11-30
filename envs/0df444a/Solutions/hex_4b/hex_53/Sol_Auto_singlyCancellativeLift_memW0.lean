-- Prove2me | solution 1 for Auto.singlyCancellativeLift_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:54:09.306985+00:00
-- url     : https://prove2.me/submissions/0e89fff0-9266-4ad6-9417-90264373b4f7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_a3.hex_a0.Thm_Auto_aux_memW0_singlyCancellativeLiftSummand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k J : ℕ) (_hJ : 1 ≤ J) (_hk : 1 ≤ k)
    (_hkn : k < n) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (singlyCancellativeLift k J rho phi) := by
  unfold singlyCancellativeLift
  apply aux_memW0_finset_sum Finset.univ
  intro j _
  exact aux_memW0_singlyCancellativeLiftSummand k (rho j) (hrho j) (phi j) (hphi j)
end Auto
