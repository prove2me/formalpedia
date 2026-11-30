-- Prove2me | solution 1 for Auto.aux_sandwichFactor_terminal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:50.656272+00:00
-- url     : https://prove2.me/submissions/4f3ea532-4e3d-4ad0-a86a-0c818d9473c3

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {k : ℕ} (i : Fin k) (a b c : Fin k → ℝ) :
    (∏ m, if m < i then a m else if i < m then b m else c m) =
      (∏ m ∈ Finset.univ.filter (fun m => m < i), a m) * c i *
        ∏ m ∈ Finset.univ.filter (fun m => i < m), b m := by
  rw [Finset.prod_filter, Finset.prod_filter]
  have hc : c i = ∏ m : Fin k, if m = i then c m else 1 := by simp
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m hm
  by_cases hmi : m < i
  · have him : ¬ i < m := not_lt_of_ge hmi.le
    simp [hmi, him, ne_of_lt hmi]
  by_cases him : i < m
  · simp [hmi, him, ne_of_gt him]
  have hEq : m = i := by omega
  simp [hEq]
end Auto
