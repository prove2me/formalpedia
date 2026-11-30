-- Prove2me | solution 1 for Auto.aux_diagonalBand_prefix_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:02.17487+00:00
-- url     : https://prove2.me/submissions/a1b06176-da31-4548-9545-caff910cc016

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_82.hex_41.Thm_Auto_aux_diagonalBand_memW0
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (H : ℕ) :
    MemKernelSequence 1 (fun j y =>
      ∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h j y) := by
  intro j
  apply aux_memW0_finset_sum
  intro h hh
  exact aux_diagonalBand_memW0 D h j
end Auto
