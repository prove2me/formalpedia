-- Prove2me | solution 1 for Auto.aux_diagonalBand_prefix_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:59:41.396286+00:00
-- url     : https://prove2.me/submissions/dcbf7eb2-1638-4016-b666-9264abdffb56

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a4.hex_9b.Thm_Auto_diagonalBandReduction
public import Theorems.hex_82.hex_41.Thm_Auto_aux_diagonalBand_memW0
public import Theorems.hex_df.hex_13.Thm_Auto_aux_kernelSequenceSeminorm_finset_sum_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (H : ℕ) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j y => ∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h j y) ≤
      ENNReal.ofReal C_diagonalBandReduction := by
  calc
    kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j y => ∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h j y) ≤
        ∑ h ∈ Finset.range (H + 1),
          kernelSequenceSeminorm n 1 (by omega) (by omega)
            (aux_diagonalBandSequence D h) := by
          exact aux_kernelSequenceSeminorm_finset_sum_le (by omega) (by omega)
            (Finset.range (H + 1)) (aux_diagonalBandSequence D)
            (fun h _ => fun j => aux_diagonalBand_memW0 D h j)
    _ ≤ ∑' h : ℕ,
        kernelSequenceSeminorm n 1 (by omega) (by omega)
          (aux_diagonalBandSequence D h) := ENNReal.sum_le_tsum _
    _ ≤ ENNReal.ofReal C_diagonalBandReduction := diagonalBandReduction hn D
end Auto
