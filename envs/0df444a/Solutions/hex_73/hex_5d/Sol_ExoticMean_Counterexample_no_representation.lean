-- Prove2me | solution 1 for ExoticMean.Counterexample.no_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:51.156134+00:00
-- url     : https://prove2.me/submissions/a3152da4-c59e-4a0b-877c-1b46317f642a

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_45.hex_4f.Thm_ExoticMean_Counterexample_exists_local_control_from_mean
public import Theorems.hex_d5.hex_fa.Thm_ExoticMean_Counterexample_counterexample_from_data
public import Theorems.hex_78.hex_c3.Thm_ExoticMean_exists_strong_mean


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
theorem _root_.solution :
    ∃ S : ALCS ℝ ℝ ℝ ∞,
      (∀ t : ℝ, 0 ≤ t → S.T t = ContinuousLinearMap.id ℝ ℝ) ∧
      (∀ t : ℝ, 0 ≤ t → ‖S.Φ t‖ = t) ∧
      ¬ HasIntegralRepresentation S ∧
      ∀ F : YoungFunction, ¬ EFAdmissible S F := by
  obtain ⟨m, hm, hpos, h1, hT, hV⟩ := exists_strong_mean
  obtain ⟨D⟩ := exists_local_control_from_mean m hpos h1 hT
  exact ⟨D.system, counterexample_from_data D h1 hV⟩
end ExoticMean.Counterexample
