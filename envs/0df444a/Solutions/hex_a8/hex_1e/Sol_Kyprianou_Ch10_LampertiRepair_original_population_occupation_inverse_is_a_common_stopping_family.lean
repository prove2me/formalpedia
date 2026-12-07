-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_population_occupation_inverse_is_a_common_stopping_family
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:18:49.822066+00:00
-- url     : https://prove2.me/submissions/f9f35615-f422-4a21-a96d-879616eb1f6c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_92.hex_b3.Thm_Kyprianou_Ch10_LampertiRepair_capped_joint_population_has_original_past_measurable_version
import Theorems.hex_bc.hex_f7.Thm_Kyprianou_Ch10_LampertiRepair_adapted_rational_clock_inverse_stops_in_right_continuation
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem true_population_occupation_has_adapted_common_path_version
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    ∃ B : Time → Ω → Mass,
      (∀ r, Measurable[naturalPast Y r] (B r)) ∧
      ∀ᵐ w ∂Y.law x, ∀ r, B r w = Clock.occupation Y.process w r := by
  obtain ⟨H,hH,hV⟩ := Kyprianou.Ch10.LampertiRepair.capped_joint_population_has_original_past_measurable_version Y hY x
  let B (r : Time) (w : Ω) := ∫⁻ s in Icc (0 : ℝ) (r : ℝ), H r (s,w)
  refine ⟨B,?_,?_⟩
  · intro r
    letI : MeasurableSpace Ω := naturalPast Y r
    change Measurable (fun w : Ω => ∫⁻ s in Icc (0 : ℝ) (r : ℝ), H r (s,w))
    exact (hH r).lintegral_prod_left' (μ := volume.restrict (Icc (0 : ℝ) (r : ℝ)))
  · filter_upwards [hV] with w hw
    intro r
    change (∫⁻ s in Icc (0 : ℝ) (r : ℝ), H r (s,w)) =
      ∫⁻ s in Icc (0 : ℝ) (r : ℝ), Y.process s.toNNReal w
    apply lintegral_congr_ae
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    refine Filter.Eventually.of_forall (fun s hs => ?_)
    change H r (s,w) = _
    rw [hw r s,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    ∃ (F : Filtration Time m) (theta : Mass → Ω → Mass),
      (∀ r, F r = naturalPast Y r) ∧
      (∀ u, IsStoppingTime F.rightCont (fun w => theta u w)) ∧
      (∀ w, Monotone (fun u => theta u w)) ∧
      (∀ᵐ w ∂Y.law x, ∀ u, theta u w = Clock.inverse (Clock.occupation Y.process w) u) := by
  obtain ⟨B,hB,hV⟩ := true_population_occupation_has_adapted_common_path_version Y hY x
  have hp := Kyprianou.Ch10.Grey.population_natural_past Y
  let F : Filtration Time m := ⟨naturalPast Y, hp.1, hp.2.1⟩
  obtain ⟨theta,hStop,hmono,hInv⟩ := Kyprianou.Ch10.LampertiRepair.adapted_rational_clock_inverse_stops_in_right_continuation F B hB
  refine ⟨F,theta,fun _ => rfl,hStop,hmono,?_⟩
  filter_upwards [hV] with w hw
  have heq : (fun r => B r w) = Clock.occupation Y.process w := funext hw
  have hm : Monotone (Clock.occupation Y.process w) := by
    intro a b hab
    exact lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab))
  have H := hInv w (heq.symm ▸ hm)
  simpa only [heq] using H
