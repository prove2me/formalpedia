-- Prove2me | solution 1 for Auto.sum_eLpNorm_lift_reductionN_toReal_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:03:22.387191+00:00
-- url     : https://prove2.me/submissions/1722ad67-8a58-47e5-9e2c-d9dee4b02976

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_c9.hex_39.Thm_Auto_eLpNorm_lift_reductionN_toReal_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (J : ℕ) :
    (∑ l : Fin J,
      (eLpNorm (aux_liftPlaneKernel (reductionNKernel n D h (l : ℤ))) 1 volume).toReal) ≤
        C_nReduction * J := by
  calc
    (∑ l : Fin J,
      (eLpNorm (aux_liftPlaneKernel (reductionNKernel n D h (l : ℤ))) 1 volume).toReal) ≤
        ∑ _ : Fin J, C_nReduction := by
      exact Finset.sum_le_sum fun l _ =>
        eLpNorm_lift_reductionN_toReal_le hn D h (l : ℤ)
    _ = C_nReduction * J := by simp [mul_comm]
end Auto
