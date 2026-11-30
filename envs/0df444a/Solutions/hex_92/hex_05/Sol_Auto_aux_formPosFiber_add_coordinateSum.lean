-- Prove2me | solution 1 for Auto.aux_formPosFiber_add_coordinateSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:07.158802+00:00
-- url     : https://prove2.me/submissions/566b1ed7-e973-4075-9d4c-0e95e2d2e564

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (x : RealVector (d + 1)) (r : ℝ) :
    aux_formPosFiber d F x (r + Auto.coordinateSum x) =
      ∏ i : Fin (d + 1),
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r)
            (eraseVector i x)) := by
  unfold aux_formPosFiber
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  funext j
  simp
end Auto
