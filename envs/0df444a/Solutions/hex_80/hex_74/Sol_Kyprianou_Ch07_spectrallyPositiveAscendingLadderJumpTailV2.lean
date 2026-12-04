-- Prove2me | solution 1 for Kyprianou.Ch07.spectrallyPositiveAscendingLadderJumpTailV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:41:55.278689+00:00
-- url     : https://prove2.me/submissions/78cf6da1-ba1e-4a18-ad65-4fe00b4d8df0

import Mathlib
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
import Theorems.hex_37.hex_f1.Thm_Kyprianou_Ch07_vigonAscendingLadderJumpTail
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem killedUnitHeightPotentialEqualsExponentialDensityV1
    (U : Measure ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hU : ∀ b : ℝ, 0 < b →
      (∫⁻ h, ENNReal.ofReal (Real.exp (-b*h)) ∂U) = (ENNReal.ofReal (q+b))⁻¹) :
    U = ((volume : Measure ℝ).restrict (Ici 0)).withDensity
      (fun h => ENNReal.ofReal (Real.exp (-q*h))) := by
  let g (c h : ℝ) := ENNReal.ofReal (Real.exp (-c*h))
  have hg (c : ℝ) : Measurable (g c) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_id.const_mul _))
  apply measureEqOfFinitePositiveLaplace
  · intro b hb
    rw [hU b hb]
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (add_pos_of_nonneg_of_pos hq hb))
  · intro b hb
    change (∫⁻ h, g b h ∂U) =
      ∫⁻ h, g b h ∂((volume : Measure ℝ).restrict (Ici 0)).withDensity (g q)
    rw [lintegral_withDensity_eq_lintegral_mul _ (hg q) (hg b)]
    have hE : g q * g b = g (q+b) := by
      funext z
      simp only [Pi.mul_apply,g,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2 <;> ring
    rw [hE, Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := (0:ℝ))).symm]
    have hp := add_pos_of_nonneg_of_pos hq hb
    rw [show (∫⁻ h in Ioi 0, g (q+b) h ∂(volume : Measure ℝ)) =
      ENNReal.ofReal (Real.exp (-(q+b)*0)/(q+b)) from
        AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi (q+b) 0 hp]
    simp only [mul_zero,Real.exp_zero,one_div,ENNReal.ofReal_inv_of_pos hp]
    exact hU b hb


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
    (Psi : Real → Complex)
    (psiDown : Real → Real) (phi0 : Real)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hSpectrallyPositive : Pi (Set.Iio 0) = 0)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hLaplaceDown : ∀ theta : Real, 0 ≤ theta →
      (∫ omega, Real.exp (-theta * X 1 omega) ∂P) =
        Real.exp (psiDown theta))
    (hPhi : 0 ≤ phi0 ∧ psiDown phi0 = 0 ∧
      (∀ theta : Real, 0 ≤ theta → psiDown theta = 0 → theta ≤ phi0))
    (hDescendingUnitExponent : ∀ theta : Real, 0 ≤ theta →
      (kappaDown (theta : Complex)).re = phi0 + theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume) :
    ∀ y : Real, 0 < y →
      PiH (Set.Ioi y) =
        ∫⁻ z : Real in Set.Ici 0,
          ENNReal.ofReal (Real.exp (-phi0 * z)) *
            Pi (Set.Ioi (y + z)) ∂volume := by
  have hV := Kyprianou.Ch07.vigonAscendingLadderJumpTail P X F Lup Ldown b sigma2
    Pi PiH Uhat etaUp driftUp phiUp Psi kappaUp kappaDown hX hNonCompound hXTriplet
    hLocalUp hLocalDown hHTriplet hAscendingLaw hAscendingExponent hDescendingLaw hPsi
    hUpCharacteristic hDownCharacteristic hWienerHopfNormalization hDescendingPotential
  have hNeg := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hTests (t : NNReal) (a : ℝ) (ha : 0 ≤ a) :
      (∫ w, let u := inverseLocalTime Ldown t w
        if u = ⊤ then 0 else Real.exp (-a * runningMaximum (fun r v => -X r v)
          (u.untopD 0) w) ∂P) = Real.exp (-(t:ℝ)*(phi0+a)) := by
    rw [← hDescendingUnitExponent a ha]
    exact hDescendingLaw t a ha
  have hU := actualScalarRenewalPotentialLaplaceFromTimeTestsV1 P (fun t w => -X t w) F Ldown
    hNeg hLocalDown (fun a => phi0+a) hTests Uhat hDescendingPotential
  have hDensity := killedUnitHeightPotentialEqualsExponentialDensityV1 Uhat phi0 hPhi.1
    (fun a ha => hU a ha.le)
  intro y hy
  have hT : Measurable (fun z : ℝ => Pi (Ioi (y+z))) := by
    apply Antitone.measurable
    intro a c hac
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  have hW : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-phi0*z))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_id.const_mul _))
  rw [hV y hy,hDensity,← lintegral_indicator measurableSet_Ici,
    lintegral_withDensity_eq_lintegral_mul _ hW (hT.indicator measurableSet_Ici)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with z hz
  simp [indicator_of_mem hz]
