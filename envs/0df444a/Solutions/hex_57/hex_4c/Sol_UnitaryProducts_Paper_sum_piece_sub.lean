-- Prove2me | solution 1 for UnitaryProducts.Paper.sum_piece_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:22:32.119679+00:00
-- url     : https://prove2.me/submissions/e544400a-c5ff-4db2-88b1-4aeb5cc1bb52

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {E : Type*} [AddCommGroup E] (l r : ℕ → E) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (r j - l j) =
      r m - l 0 - ∑ j ∈ Finset.range m, (l (j + 1) - r j) := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_sub_distrib,
    Finset.sum_range_succ' l]
  abel
end UnitaryProducts.Paper
