-- Prove2me | solution 1 for Auto.doublyCauchySchwarzKernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:41:46.656423+00:00
-- url     : https://prove2.me/submissions/b0ee153d-a91d-46e2-84fb-cc1ed7c9eac2

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_aa.hex_a1.Thm_Auto_diagonalConvolution_memW0
public import Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n J : ℕ) (_hn : 1 ≤ n) (_hJ : 1 ≤ J)
    (rho : Fin J → MKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) (i : Fin (n - 1)) :
    MemW0 (doublyCauchySchwarzKernel rho phi i) := by
  unfold doublyCauchySchwarzKernel
  apply aux_memW0_finset_sum Finset.univ
  intro j _
  exact diagonalConvolution_memW0 (n - 1) (rho j) (hrho j) i
    (realConvolution (phi j) (phi j)) (aux_realConvolution_memW0 _ _ (hphi j) (hphi j))
end Auto
