-- Prove2me | solution 1 for Auto.aux_mToK_tensorSquareExtension_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:02:44.508171+00:00
-- url     : https://prove2.me/submissions/720e70ba-e806-4c51-96d0-5c80773ae28a

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_78.hex_e0.Thm_Auto_aux_integral_realVector_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (tildeM : MKernel 0) (phi : ℝ → ℝ)
    (u : RealVector 1 × ℝ) :
    mToK 1 (by omega) (tensorSquareExtension 1 (by omega) (0 : Fin 1) tildeM phi) u =
      tildeM default * phi (u.1 0 + u.2) * phi u.2 := by
  have htilde (x : RealVector 0 × RealVector 0) : tildeM x = tildeM default := by
    congr 1
    exact Subsingleton.elim _ _
  unfold mToK
  rw [aux_integral_realVector_zero]
  simp only [tensorSquareExtension, Nat.add_one_sub_one, aux_eraseVector, mToKPoint, lastIndex,
    tsub_self, Fin.zero_eta, Fin.isValue, coordinateSum, Finset.univ_eq_empty, Pi.default_def,
    Finset.sum_const, Finset.card_empty, zero_nsmul, sub_zero, Fin.val_eq_zero, dite_eq_ite,
    Nat.reduceAdd, Fin.cast_eq_self, Fin.zero_succAbove, Fin.succ_ne_zero, ↓reduceIte, tensorSquare]
  rw [htilde]
  ring
end Auto
