-- Prove2me | solution 1 for ExoticMean.Counterexample.LocalControlData.kappa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:56.184136+00:00
-- url     : https://prove2.me/submissions/e177c5c0-9e40-4617-92f0-465547f3cb7d

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
public import Theorems.hex_2c.hex_10.Thm_ExoticMean_Counterexample_inputOne_norm_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization
open ExoticMean.Counterexample.LocalControlData
variable {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)
namespace ExoticMean.Counterexample.LocalControlData
theorem _root_.solution (t : ℝ) (ht : 0 ≤ t) : ‖D.system.Φ t‖ = t := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ ht
    intro u
    rw [show D.system.Φ t u = D.out t u from D.phi_apply t ht u]
    exact D.bound t ht u
  · have hone : D.system.Φ t inputOne = t :=
      (D.phi_apply t ht inputOne).trans (D.one_value t ht)
    calc
      t = ‖D.system.Φ t inputOne‖ := by rw [hone, Real.norm_eq_abs, abs_of_nonneg ht]
      _ ≤ ‖D.system.Φ t‖ * ‖inputOne‖ := (D.system.Φ t).le_opNorm inputOne
      _ ≤ ‖D.system.Φ t‖ * 1 :=
        mul_le_mul_of_nonneg_left inputOne_norm_le (norm_nonneg _)
      _ = ‖D.system.Φ t‖ := mul_one _
end ExoticMean.Counterexample.LocalControlData
