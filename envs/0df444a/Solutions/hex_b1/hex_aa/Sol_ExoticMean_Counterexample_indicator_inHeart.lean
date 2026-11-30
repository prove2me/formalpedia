-- Prove2me | solution 1 for ExoticMean.Counterexample.indicator_inHeart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:05.588373+00:00
-- url     : https://prove2.me/submissions/1793e990-c5ec-4b68-99b7-1be5acd42afb

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_9d.hex_62.Thm_ExoticMean_Counterexample_indicator_modular

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
namespace ExoticMean.Counterexample
theorem _root_.solution (F : YoungFunction) {A : Set ℝ}
    (hA : MeasurableSet A) (hAC : A ⊆ cell) :
    InHeart F 1 (inputIndicator A hA) := by
  intro lam hlam
  rw [indicator_modular F hA hAC lam]
  exact ENNReal.ofReal_lt_top
end ExoticMean.Counterexample
