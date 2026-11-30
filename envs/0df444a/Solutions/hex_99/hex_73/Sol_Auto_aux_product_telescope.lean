-- Prove2me | solution 1 for Auto.aux_product_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:32:23.645791+00:00
-- url     : https://prove2.me/submissions/52436ffa-4f82-4584-b901-9291774e0032

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      (∏ j ∈ Finset.range i, b j) * (a i - b i) *
        (∏ j ∈ Finset.Ico (i + 1) n, a j)) =
      (∏ j ∈ Finset.range n, a j) - ∏ j ∈ Finset.range n, b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    have htail (i : ℕ) (hi : i < n) :
        (∏ j ∈ Finset.Ico (i + 1) (n + 1), a j) =
          (∏ j ∈ Finset.Ico (i + 1) n, a j) * a n := by
      exact Finset.prod_Ico_succ_top (f := a) (by omega)
    have hsum :
        (∑ i ∈ Finset.range n,
          (∏ j ∈ Finset.range i, b j) * (a i - b i) *
            (∏ j ∈ Finset.Ico (i + 1) (n + 1), a j)) =
          (∑ i ∈ Finset.range n,
            (∏ j ∈ Finset.range i, b j) * (a i - b i) *
              (∏ j ∈ Finset.Ico (i + 1) n, a j)) * a n := by
      calc
        (∑ i ∈ Finset.range n,
          (∏ j ∈ Finset.range i, b j) * (a i - b i) *
            (∏ j ∈ Finset.Ico (i + 1) (n + 1), a j)) =
            ∑ i ∈ Finset.range n,
              ((∏ j ∈ Finset.range i, b j) * (a i - b i) *
                (∏ j ∈ Finset.Ico (i + 1) n, a j)) * a n := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [htail i (Finset.mem_range.mp hi)]
              ring
        _ = (∑ i ∈ Finset.range n,
              (∏ j ∈ Finset.range i, b j) * (a i - b i) *
                (∏ j ∈ Finset.Ico (i + 1) n, a j)) * a n := by
              rw [Finset.sum_mul]
    rw [hsum]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [ih]
    ring
end Auto
