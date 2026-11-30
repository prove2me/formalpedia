-- Prove2me | solution 1 for Auto.aux_mToK_diagonalConvolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:25:58.142219+00:00
-- url     : https://prove2.me/submissions/b21e1549-24fe-4076-a8de-633a4623d68e

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_f1.hex_fb.Thm_Auto_aux_mToK_diagonalConvolution_last
public import Theorems.hex_1c.hex_9a.Thm_Auto_aux_mToK_diagonalConvolution_nonlast

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k : ℕ) (hk : 1 ≤ k) (rho : MKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin k) :
    mToK k hk (diagonalConvolution rho i phi) =
      fun z => ∫ q : ℝ, mToK k hk rho (z.1, z.2 - q) * phi q := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ d =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using aux_mToK_diagonalConvolution_last d rho hrho phi hphi
    · simpa using aux_mToK_diagonalConvolution_nonlast d j rho hrho phi hphi
end Auto
