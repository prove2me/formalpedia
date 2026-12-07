-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_ordered_inverse_stopped_history_carries_reverse_observations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:28:45.259487+00:00
-- url     : https://prove2.me/submissions/4fabee8f-5d92-4ecf-bec4-597b3ee74751

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
import Theorems.hex_93.hex_cd.Thm_Kyprianou_Ch10_LampertiRepair_measurable_mass_evaluation_at_true_extended_stopping_time
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (Y : Time → Ω → Mass)
    (hAd : ∀ t, Measurable[F.rightCont t] (Y t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (θ : Mass → Ω → Mass) (hθ : ∀ a, IsStoppingTime F.rightCont (θ a))
    (hMon : ∀ w, Monotone (fun a => θ a w)) :
    ∃ G : Filtration Time m, ∃ V : Time → Ω → Mass,
      (∀ a, G a = (hθ (a : Mass)).measurableSpace) ∧
      (∀ a, Measurable[G a] (V a)) ∧
      ∀ a : Time, V a =ᵐ[P] fun w =>
        if θ a w = ⊤ then 0 else Y (θ a w).toNNReal w := by
  let G : Filtration Time m :=
    ⟨fun a => (hθ (a : Mass)).measurableSpace,
      fun a b hab => (hθ (a : Mass)).measurableSpace_mono (hθ (b : Mass))
        (fun w => hMon w (ENNReal.coe_le_coe.mpr hab)),
      fun a => (hθ (a : Mass)).measurableSpace_le⟩
  have H (a : Time) := Kyprianou.Ch10.LampertiRepair.measurable_mass_evaluation_at_true_extended_stopping_time P F Y hAd hRC (θ (a : Mass)) (hθ (a : Mass))
  choose V hV hEq using H
  exact ⟨G,V,fun _ => rfl,hV,hEq⟩
