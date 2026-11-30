-- Prove2me | solution 1 for ExoticMean.Periodization.TestFunction.periodize_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:43.045578+00:00
-- url     : https://prove2.me/submissions/3d952f09-87eb-42d5-b4e8-504591b7aa38

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
namespace TestFunction
theorem _root_.solution (f : TestFunction) : ⇑(periodize f).val =ᵐ[volume] raw f.val :=
  f.raw_memLp.coeFn_toLp
end TestFunction
end ExoticMean.Periodization
