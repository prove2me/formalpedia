-- Prove2me | solution 1 for ExoticMean.Counterexample.indicator_modular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:30.557668+00:00
-- url     : https://prove2.me/submissions/e9648bef-ae70-4241-b441-930d2ad0a842

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_3f.hex_3a.Thm_ExoticMean_Counterexample_ae_on_cell
public import Theorems.hex_07.hex_17.Thm_ExoticMean_Counterexample_measure_ne_top_of_subset_cell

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
    (hA : MeasurableSet A) (hAC : A ⊆ cell) (lam : ℝ) :
    modular F 1 (inputIndicator A hA) lam =
      ENNReal.ofReal ((volume A).toReal * F.toFun (1 / lam)) := by
  have hrep := ae_on_cell (linftyIndicator_ae muPlus A hA)
  have heq : (fun s => ENNReal.ofReal (F.toFun (|inputIndicator A hA s| / lam)))
      =ᵐ[volume.restrict cell]
      A.indicator (fun _ => ENNReal.ofReal (F.toFun (1 / lam))) := by
    filter_upwards [hrep] with s hs
    dsimp [inputIndicator]
    rw [hs]
    by_cases h : s ∈ A <;> simp [Set.indicator, h, F.zero]
  change (∫⁻ s, ENNReal.ofReal (F.toFun (|inputIndicator A hA s| / lam))
    ∂volume.restrict cell) = _
  rw [lintegral_congr_ae heq, lintegral_indicator hA]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Measure.restrict_apply hA, inter_eq_left.mpr hAC]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal
    (measure_ne_top_of_subset_cell hAC)]
  simp [mul_comm]
end ExoticMean.Counterexample
