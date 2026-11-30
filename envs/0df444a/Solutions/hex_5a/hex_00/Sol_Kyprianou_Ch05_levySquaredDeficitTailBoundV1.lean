-- Prove2me | solution 1 for Kyprianou.Ch05.levySquaredDeficitTailBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:27:18.10552+00:00
-- url     : https://prove2.me/submissions/b69de034-08fb-4cfb-b639-90d744e01f31

import Theorems.hex_af.hex_31.Thm_Kyprianou_Ch05_positiveLevyDeficitIntegrable
import Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch05_positiveTailFiniteFromLevyIntegrabilityV1
import Theorems.hex_a2.hex_dd.Thm_Kyprianou_Ch05_passageSquaredExponentialDeficitV1
import Theorems.hex_d3.hex_1e.Thm_Kyprianou_Ch05_unkilledExponentSecondDifferenceV1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Squared Laplace deficit bounds the positive Levy tail. -/
theorem solution (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (s e : Real) (hs : 0 < s) (he : 0 < e) :
    (Pi (Ioi (e/s))).toReal * (1-Real.exp (-e))^2 ≤ 2*Phi s-Phi (2*s) := by
  let f : Real → Real := fun v => (1-Real.exp (-s*v))^2
  let C := (1-Real.exp (-e))^2
  have hp : 0 < e/s := div_pos he hs
  have hsub : Ioi (e/s) ⊆ Ioi (0 : Real) := Ioi_subset_Ioi hp.le
  have hfi : IntegrableOn f (Ioi 0) Pi := by
    apply (positiveLevyDeficitIntegrable Pi h.2.2.2.1 s hs).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    have h0 : 0 ≤ 1-Real.exp (-s*v) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hv0.le))
    have h1 : 1-Real.exp (-s*v) ≤ 1 := by linarith [Real.exp_pos (-s*v)]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  haveI : IsFiniteMeasure (Pi.restrict (Ioi (e/s))) :=
    ⟨by simpa using positiveTailFiniteFromLevyIntegrabilityV1 Pi h.2.2.2.1 _ hp⟩
  rw [unkilledExponentSecondDifferenceV1 d Pi Phi h s hs]
  calc
    _ = ∫ v in Ioi (e/s), C ∂Pi := by
      simp only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,C,Measure.real,
        Measure.restrict_apply_univ]
    _ ≤ ∫ v in Ioi (e/s), f v ∂Pi := by
      apply integral_mono_ae (integrable_const C) (hfi.mono_set hsub)
      filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with v hv
      have hv' := (div_lt_iff₀ hs).mp hv
      have hsve : e ≤ s*v := by linarith [mul_comm v s]
      simpa only [C,f,neg_mul] using passageSquaredExponentialDeficitV1 s v e he hsve
    _ ≤ _ := setIntegral_mono_set hfi
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)
