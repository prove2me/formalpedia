-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.signedJointJumpIntegralSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:13:45.488278+00:00
-- url     : https://prove2.me/submissions/bbe18a1c-11d8-4acd-90da-58defd13d80c

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The signed restrictions add to the total jump exponent when the zero axis is null. -/
theorem solution (J : Measure (NNReal × Real)) (F : NNReal × Real → Complex)
    (hF : Integrable F J) (hz : J {z | z.2 = 0} = 0) :
    (∫ z, F z ∂J.restrict {z | 0 < z.2}) +
      (∫ z, F z ∂J.restrict {z | z.2 < 0}) = ∫ z, F z ∂J := by
  let S : Set (NNReal × Real) := {z | 0 < z.2}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  have he : J.restrict Sᶜ = J.restrict {z | z.2 < 0} := by
    apply Measure.restrict_congr_set
    have hn : ∀ᵐ z ∂J, z.2 ≠ 0 := ae_iff.mpr (by simpa only [not_ne_iff] using hz)
    filter_upwards [hn] with z h
    change (¬ 0 < z.2) = (z.2 < 0)
    exact propext ⟨fun h' => lt_of_le_of_ne (le_of_not_gt h') h, fun h' => not_lt_of_ge h'.le⟩
  rw [← he, ← integral_add_measure hF.restrict hF.restrict,
    Measure.restrict_add_restrict_compl hs]
