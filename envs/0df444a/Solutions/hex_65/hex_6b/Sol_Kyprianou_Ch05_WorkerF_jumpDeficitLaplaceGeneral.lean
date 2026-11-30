-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.jumpDeficitLaplaceGeneral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:49.188786+00:00
-- url     : https://prove2.me/submissions/464f90db-e5f0-401e-afff-41f2fd032742

import Theorems.hex_40.hex_47.Thm_Kyprianou_Ch05_killedSubordinatorRealLaplaceAnchorV1
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The Levy measure is supported on positive jumps, so the integrable exponential deficit divided by the Laplace argument has the transform specified by the triplet. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (θ : ℝ) (hθ : 0 < θ) :
    0 ≤ (Phi θ - eta - d*θ)/θ ∧
    (∫⁻ z, ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi) =
      ENNReal.ofReal ((Phi θ - eta - d*θ)/θ) := by
  have hi := (killedSubordinatorRealLaplaceAnchorV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw).1
  have hnonneg (z : ℝ) (hz : 0 < z) : 0 ≤ 1 - Real.exp (-θ*z) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hz.le
  have hfi : Integrable (fun z : ℝ => 1 - Real.exp (-θ*z)) (Pi.restrict (Ioi 0)) := by
    apply (hi.const_mul (max 1 θ)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' : 0 < z := hz
    rw [Real.norm_eq_abs,abs_of_nonneg (hnonneg z hz'),abs_of_nonneg hz'.le]
    rcases le_total z 1 with h | h
    · rw [min_eq_right h]
      have hle := Real.add_one_le_exp (-θ*z)
      have hb := mul_le_mul_of_nonneg_right (le_max_right 1 θ) hz'.le
      linarith
    · rw [min_eq_left h,mul_one]
      linarith [Real.exp_pos (-θ*z),le_max_left (1 : ℝ) θ]
  have hPi : Pi.restrict (Ioi 0) = Pi := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hTriplet.2.2.1] with z hz
    exact lt_of_not_ge (show ¬ z ≤ 0 from hz)
  have hfi' : Integrable (fun z : ℝ => 1 - Real.exp (-θ*z)) Pi := by
    simpa only [hPi] using hfi
  have hn : ∀ᵐ z ∂Pi, 0 ≤ (1-Real.exp (-θ*z))/θ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hTriplet.2.2.1] with z hz
    exact div_nonneg (hnonneg z (lt_of_not_ge (show ¬ z ≤ 0 from hz))) hθ.le
  have hformula : (∫ z, (1-Real.exp (-θ*z))/θ ∂Pi) = (Phi θ - eta - d*θ)/θ := by
    rw [integral_div]
    have he := hTriplet.2.2.2.2 θ hθ.le
    rw [hPi] at he
    congr 1
    linarith
  refine ⟨?_,?_⟩
  · rw [← hformula]
    exact integral_nonneg_of_ae hn
  · rw [← ofReal_integral_eq_lintegral_ofReal (hfi'.div_const θ) hn,hformula]
