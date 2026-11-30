-- Prove2me | solution 1 for ExoticMean.Periodization.TestFunction.summable_shifts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:16.659124+00:00
-- url     : https://prove2.me/submissions/a92f6b08-f4f0-4e7b-b181-b6c2438ca93d

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_70.hex_21.Thm_ExoticMean_Periodization_finite_shifts

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
namespace TestFunction
theorem _root_.solution (f : TestFunction) (r : ℝ) :
    Summable (fun k : ℤ => f.val (r + k)) :=
  summable_of_hasFiniteSupport (finite_shifts f r)
end TestFunction
end ExoticMean.Periodization
