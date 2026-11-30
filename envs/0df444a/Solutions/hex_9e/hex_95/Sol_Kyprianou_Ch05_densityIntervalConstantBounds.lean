-- Prove2me | solution 1 for Kyprianou.Ch05.densityIntervalConstantBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:32:46.156631+00:00
-- url     : https://prove2.me/submissions/2da305a1-4f59-4a4c-af63-c74d34775828

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Integrate constant lower and upper bounds over a positive interval. -/
theorem solution (U : Measure Real) (u : Real → Real) (a b m M : Real)
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hd : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x => ENNReal.ofReal (u x)))
    (hf : U (Ioc a b) < ⊤)
    (hb : ∀ z ∈ Ioc a b, m ≤ u z ∧ u z ≤ M) :
    m*(b-a) ≤ (U (Ioc a b)).toReal ∧ (U (Ioc a b)).toReal ≤ M*(b-a) := by
  have he : Ioc a b ∩ Ici (0 : Real) = Ioc a b :=
    inter_eq_left.mpr (fun _ hz => ha.trans hz.1.le)
  have hU : U (Ioc a b) = ∫⁻ z in Ioc a b, ENNReal.ofReal (u z) := by
    rw [hd, withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, he]
  have hl : ENNReal.ofReal m * volume (Ioc a b) ≤ U (Ioc a b) := by
    rw [hU, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
    exact ENNReal.ofReal_le_ofReal (hb z hz).1
  have hu : U (Ioc a b) ≤ ENNReal.ofReal M * volume (Ioc a b) := by
    rw [hU, ← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
    exact ENNReal.ofReal_le_ofReal (hb z hz).2
  rw [Real.volume_Ioc] at hl hu
  have htop : ENNReal.ofReal M * ENNReal.ofReal (b-a) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using
    And.intro (ENNReal.toReal_mono hf.ne hl) (ENNReal.toReal_mono htop hu)
