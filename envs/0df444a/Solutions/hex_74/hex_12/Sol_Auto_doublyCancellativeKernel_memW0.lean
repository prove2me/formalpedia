-- Prove2me | solution 1 for Auto.doublyCancellativeKernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:10.392311+00:00
-- url     : https://prove2.me/submissions/df067192-6e94-4d7c-af2c-5e798c7da62d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_99.hex_19.Thm_Auto_aux_memW0_doublyCancellativeSummand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n J : ℕ) (_hn : 1 ≤ n) (_hJ : 1 ≤ J)
    (rho : Fin J → KKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (doublyCancellativeKernel n J rho phi) := by
  unfold doublyCancellativeKernel
  apply aux_memW0_finset_sum Finset.univ
  intro j _
  exact aux_memW0_doublyCancellativeSummand (n - 1) (rho j) (hrho j) (phi j) (hphi j)
end Auto
