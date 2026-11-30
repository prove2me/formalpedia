-- Prove2me | solution 1 for Auto.vanishingDiagonalReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:00:38.824329+00:00
-- url     : https://prove2.me/submissions/1901473e-79f9-4634-9868-035a9e5a1074

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_62.hex_ed.Thm_Auto_aux_diagonalBand_prefix_tendsto
public import Theorems.hex_7a.hex_71.Thm_Auto_aux_diagonalBand_target_mem
public import Theorems.hex_6a.hex_aa.Thm_Auto_aux_diagonalBand_prefix_mem
public import Theorems.hex_95.hex_67.Thm_Auto_aux_diagonalBand_prefix_bound
public import Theorems.hex_b5.hex_32.Thm_Auto_aux_kernelSequenceSeminorm_le_of_prefix_tendsto_eLpNorm


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (hsupport : aux_frequencyDiagonalBound D) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => aux_liftPlaneKernel (D.kernel j)) ≤
        ENNReal.ofReal C_diagonalBandReduction := by
  let P : ℕ → KernelSequence 1 := fun H j y =>
    ∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h j y
  apply Auto.aux_kernelSequenceSeminorm_le_of_prefix_tendsto_eLpNorm
    (by omega) (by omega)
    (fun j => aux_liftPlaneKernel (D.kernel j)) P
      (ENNReal.ofReal C_diagonalBandReduction)
  · exact aux_diagonalBand_target_mem D
  · intro H
    exact aux_diagonalBand_prefix_mem D H
  · intro H
    exact aux_diagonalBand_prefix_bound hn D H
  · intro J
    simpa [P] using aux_diagonalBand_prefix_tendsto D hsupport J
end Auto
