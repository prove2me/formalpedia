-- Prove2me | solution 1 for ExoticMean.Counterexample.inputIndicator_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:04.792288+00:00
-- url     : https://prove2.me/submissions/603032ee-5ce5-45b8-8c4b-7dc6ebbbe913

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_3f.hex_3a.Thm_ExoticMean_Counterexample_ae_on_cell
public import Theorems.hex_28.hex_df.Thm_ExoticMean_PeriodicSet_integral_indicator


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
namespace ExoticMean.Counterexample
theorem _root_.solution {A : Set ℝ} (hA : MeasurableSet A) (hAC : A ⊆ cell) :
    (∫ r in cell, inputIndicator A hA r) = (volume A).toReal := by
  unfold inputIndicator
  rw [integral_congr_ae (ae_on_cell (linftyIndicator_ae muPlus A hA))]
  rw [MeasureTheory.integral_indicator hA]
  simp [Measure.real, Measure.restrict_apply, hA, inter_eq_left.mpr hAC]
end ExoticMean.Counterexample
