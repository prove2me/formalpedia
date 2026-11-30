-- Prove2me | solution 1 for Auto.aux_mToK_cauchySchwarzKernel_eq_singlyCancellative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:31:53.25691+00:00
-- url     : https://prove2.me/submissions/6b5e80ef-23b9-40c8-8c7b-93153f456d26

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_aa.hex_a1.Thm_Auto_diagonalConvolution_memW0
public import Theorems.hex_be.hex_e5.Thm_Auto_aux_mToK_diagonalConvolution
public import Theorems.hex_7a.hex_62.Thm_Auto_aux_mToK_finset_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hk : 1 ≤ k) (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) (i : Fin k) :
    mToK k hk (cauchySchwarzKernel rho phi i) =
      singlyCancellativeKernel k J (fun j => mToK k hk (rho j)) phi := by
  unfold cauchySchwarzKernel
  rw [aux_mToK_finset_sum k J hk]
  · funext z
    unfold singlyCancellativeKernel
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (aux_mToK_diagonalConvolution k hk (rho j) (hrho j)
      (phi j) (hphi j) i) z
  · intro j
    exact diagonalConvolution_memW0 k (rho j) (hrho j) i (phi j) (hphi j)
end Auto
