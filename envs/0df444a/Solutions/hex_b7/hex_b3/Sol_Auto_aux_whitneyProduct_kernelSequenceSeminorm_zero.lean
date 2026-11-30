-- Prove2me | solution 1 for Auto.aux_whitneyProduct_kernelSequenceSeminorm_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:43.742918+00:00
-- url     : https://prove2.me/submissions/9cbefd22-30a9-4609-bceb-f2005d73e28f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    kernelSequenceSeminorm n k hk hkn (0 : KernelSequence k) = 0 := by
  unfold kernelSequenceSeminorm
  simp [prismForm, mToK, prismBrascampLiebForm]
end Auto
