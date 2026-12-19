-- Prove2me | solution 1 for DatasetValuationPMI.pointwise_mutual_parameter_information
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:29:33.040387+00:00
-- url     : https://prove2.me/submissions/e397347a-efa4-46ac-8f00-82f6f563fdb8

import Definitions.hex_6c.hex_2c.Def_DatasetValuationPMI_ParameterInformation
import Mathlib
import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian
open MeasureTheory DatasetValuationPMI

private theorem decompose
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t)
    (hprior : FiniteDensityKL (M.posteriorDT d t) M.prior)
    (hD : FiniteDensityKL (M.posteriorDT d t) (M.posteriorD d))
    (hT : FiniteDensityKL (M.posteriorDT d t) (M.posteriorT t)) :
    posteriorPMIScore M η d t =
      densityKL (M.posteriorDT d t) M.prior -
      densityKL (M.posteriorDT d t) (M.posteriorD d) -
      densityKL (M.posteriorDT d t) (M.posteriorT t) := by
  have same (x : Θ) (hp : 0 < M.prior x) (hd : 0 < M.posteriorD d x)
      (ht : 0 < M.posteriorT t x) (hdt : 0 < M.posteriorDT d t x) :
      Real.log ((M.posteriorD d x * M.posteriorT t x) / (M.prior x * M.posteriorDT d t x)) =
        pointwiseMutualInformation M d t := by
    symm
    unfold pointwiseMutualInformation
    apply congrArg Real.log
    apply (div_eq_div_iff (mul_pos hsupport.2.2.2.2.1 hsupport.2.2.2.2.2.1).ne' (mul_pos hp hdt).ne').mpr
    calc
      _ = M.prior x * (M.posteriorDT d t x * M.jointData (d,t)) := by ring
      _ = (M.posteriorD d x * M.marginalD d) * (M.posteriorT t x * M.marginalT t) := by
        rw [M.bayesD,M.bayesT,M.bayesDT]; ring
      _ = _ := by ring
  have hη := same η hsupport.1 hsupport.2.1 hsupport.2.2.1 hsupport.2.2.2.1
  unfold posteriorPMIScore densityKL
  rw [hη, ← integral_sub hprior.2 hD.2]
  have hdiff := integral_sub (hprior.2.sub hD.2) hT.2
  simp only [Pi.sub_apply] at hdiff
  rw [← hdiff]
  calc
    _ = ∫ x, M.posteriorDT d t x * pointwiseMutualInformation M d t ∂μΘ := by
      rw [integral_mul_const,(M.posteriorDT d t).integral_eq_one,one_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hprior.1, hD.1, hT.1] with x hp hd ht
      by_cases h : M.posteriorDT d t x = 0
      · simp [h]
      have h₁ := hp.resolve_left h
      have h₂ := hd.resolve_left h
      have h₃ := ht.resolve_left h
      rw [← same x h₁ h₂ h₃ (lt_of_le_of_ne ((M.posteriorDT d t).nonnegative x) (Ne.symm h))]
      simp only [h, ↓reduceIte]
      rw [Real.log_div (mul_pos h₂ h₃).ne' (mul_ne_zero h₁.ne' h), Real.log_mul h₂.ne' h₃.ne',
        Real.log_mul h₁.ne' h, Real.log_div h h₁.ne', Real.log_div h h₂.ne', Real.log_div h h₃.ne']
      ring

theorem solution
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t)
    (hprior : FiniteDensityKL (M.posteriorDT d t) M.prior)
    (hD : FiniteDensityKL (M.posteriorDT d t) (M.posteriorD d))
    (hT : FiniteDensityKL (M.posteriorDT d t) (M.posteriorT t)) :
    let B := posteriorBundle M d t
    posteriorPMIScore M η d t =
        parameterInformationD B + parameterInformationT B - parameterInformationUnion B ∧
      posteriorPMIScore M η d t = pointwiseMutualParameterInformation B ∧
      pointwiseMutualParameterInformation B =
        parameterInformationD B - conditionalParameterInformationDGivenT B ∧
      pointwiseMutualParameterInformation B =
        parameterInformationT B - conditionalParameterInformationTGivenD B := by
  have h := decompose M η d t hsupport hprior hD hT
  have hself : densityKL (M.posteriorDT d t) (M.posteriorDT d t) = 0 := by
    unfold densityKL
    have hzero (x : Θ) :
        (if M.posteriorDT d t x = 0 then 0 else
          M.posteriorDT d t x * Real.log (M.posteriorDT d t x / M.posteriorDT d t x)) = 0 := by
      split
      · rfl
      · rename_i hx; rw [div_self hx, Real.log_one,mul_zero]
    simp_rw [hzero]
    exact integral_zero _ _
  simp only [pointwiseMutualParameterInformation, parameterInformationD, parameterInformationT,
    parameterInformationUnion, conditionalParameterInformationDGivenT,
    conditionalParameterInformationTGivenD, posteriorBundle, hself, h]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring
