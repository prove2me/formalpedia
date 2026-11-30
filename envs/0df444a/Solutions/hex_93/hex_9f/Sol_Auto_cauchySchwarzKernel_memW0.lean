-- Prove2me | solution 1 for Auto.cauchySchwarzKernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:24.597986+00:00
-- url     : https://prove2.me/submissions/29a1d069-ee2c-431b-9d65-a04d5503865d

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_aa.hex_a1.Thm_Auto_diagonalConvolution_memW0
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k J : ℕ) (_hk : 1 ≤ k) (_hkn : k < n - 1)
    (_hJ : 1 ≤ J) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j)) (i : Fin k) :
    MemW0 (cauchySchwarzKernel rho phi i) := by
  unfold cauchySchwarzKernel
  apply aux_memW0_finset_sum Finset.univ
  intro j _
  exact diagonalConvolution_memW0 k (rho j) (hrho j) i (phi j) (hphi j)
end Auto
