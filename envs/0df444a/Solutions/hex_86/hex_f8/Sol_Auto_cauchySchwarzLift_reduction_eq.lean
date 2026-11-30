-- Prove2me | solution 1 for Auto.cauchySchwarzLift_reduction_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:56.413155+00:00
-- url     : https://prove2.me/submissions/d76e5127-3109-42a7-865b-cf803847a0ff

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
theorem _root_.solution {n : ℕ} (D : ReductionData)
    (h : ℕ) (J : ℕ) :
    (fun y => ∑ j ∈ Finset.range J,
      reductionMajorantKernel n D h (j : ℤ) y) =
      cauchySchwarzLift
        (fun l : Fin J => aux_liftPlaneKernel (reductionNKernel n D h (l.1 : ℤ)))
        (fun l : Fin J => reductionSigma D h (l.1 : ℤ)) := by
  funext y
  unfold cauchySchwarzLift reductionMajorantKernel aux_liftPlaneKernel tensorSquare
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l hl
  simp [Finset.mem_range.mp hl]
  ring
end Auto
