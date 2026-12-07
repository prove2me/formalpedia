-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reciprocal_clock_has_requested_level_at_positive_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:48:52.921394+00:00
-- url     : https://prove2.me/submissions/adc9719d-917a-4ae2-b540-0fae644b34b7

import Theorems.hex_09.hex_4a.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_clock_shifts
import Theorems.hex_04.hex_09.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_value_le_level_at_finite_inverse
import Theorems.hex_ac.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_finite_clock_inverse_has_requested_level
import Theorems.hex_b3.hex_5c.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_clock_continuous_before_integrability_horizon
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    (X : Time → ℝ) (s a : Time) (hX : Measurable X)
    (hR : ContinuousWithinAt X (Ici a) a) (hPos : 0 < X a)
    (hInv : Clock.inverse (Clock.reciprocal (fun t (_ : Unit) => X t) ()) (s : Mass) = (a : Mass)) :
    Clock.reciprocal (fun t (_ : Unit) => X t) () a = (s : Mass) := by
  let f (t : ℝ) := Clock.positiveReciprocal (X t.toNNReal)
  let A := Clock.reciprocal (fun t (_ : Unit) => X t) ()
  have hM : Monotone A := fun _ _ hle => lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast hle))
  have h0 : A 0 = 0 := by
    change (∫⁻ v in Icc (0 : ℝ) (0 : ℝ), f v ∂(volume : Measure ℝ)) = 0
    rw [Icc_self,Measure.restrict_singleton,measure_singleton,zero_smul,lintegral_zero_measure]
  have hLa : A a ≤ (s : Mass) := Kyprianou.Ch10.LampertiRepair.occupation_clock_value_le_level_at_finite_inverse f _ a hInv
  let c := X a / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : c < X a := by dsimp [c]; linarith
  have E := hR.tendsto.eventually (Ioi_mem_nhds hC)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp E
  let r := Real.toNNReal (δ/2)
  have hr : 0 < r := Real.toNNReal_pos.mpr (by positivity)
  have hrδ : (r : ℝ) < δ := by rw [Real.coe_toNNReal _ (by positivity)]; linarith
  have hBound (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (r : ℝ)) :
      Clock.positiveReciprocal (X (a+v.toNNReal)) ≤ ENNReal.ofReal c⁻¹ := by
    have hDist : a+v.toNNReal ∈ Metric.ball a δ := by
      rw [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_add,Real.coe_toNNReal _ hv.1]
      simpa only [add_sub_cancel_left, abs_of_nonneg hv.1] using hv.2.trans_lt hrδ
    have hLo : c < X (a+v.toNNReal) := hBall ⟨hDist,by simp⟩
    unfold Clock.positiveReciprocal
    rw [if_pos (hc.trans hLo)]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hc hLo.le)
  have hFinShift : Clock.reciprocal (fun t (_ : Unit) => X (a+t)) () r ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal c⁻¹ * ENNReal.ofReal (r : ℝ))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    change (∫⁻ v in Icc (0 : ℝ) (r : ℝ), Clock.positiveReciprocal (X (a+v.toNNReal)) ∂(volume : Measure ℝ)) ≤ _
    calc
      _ ≤ ∫⁻ v in Icc (0 : ℝ) (r : ℝ), ENNReal.ofReal c⁻¹ ∂(volume : Measure ℝ) := by
        apply lintegral_mono_ae
        exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hBound)
      _ = _ := by rw [setLIntegral_const,Real.volume_Icc,sub_zero]
  have hFin : A (a+r) ≠ ⊤ := by
    rw [show A (a+r) = _ from Kyprianou.Ch10.LampertiRepair.reciprocal_clock_shifts X a r]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top hLa,hFinShift⟩
  have hf : Measurable f := by
    let H : ℝ → Mass := Clock.positiveReciprocal
    have hH : Measurable H := by
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (ENNReal.measurable_ofReal.comp measurable_inv) measurable_const
    exact hH.comp (hX.comp measurable_real_toNNReal)
  exact Kyprianou.Ch10.LampertiRepair.finite_clock_inverse_has_requested_level A (s : Mass) a hM
    (h0.trans_le zero_le) hInv
    (Kyprianou.Ch10.LampertiRepair.finite_occupation_clock_continuous_before_integrability_horizon f hf a (a+r) (lt_add_of_pos_right _ hr) hFin)
