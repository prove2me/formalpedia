-- Prove2me | solution 1 for DatasetValuationPMI.conditional_independence_posterior_ratio
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:25:33.531799+00:00
-- url     : https://prove2.me/submissions/9a8b7b4d-b786-458c-a15e-a8df54ccaa11

import Mathlib
import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian
open MeasureTheory DatasetValuationPMI

theorem solution
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t) :
    M.conditionalTGivenD d t / M.marginalT t =
      (M.posteriorD d η * M.posteriorT t η) /
        (M.prior η * M.posteriorDT d t η) := by
  trans M.jointData (d,t) / (M.marginalD d * M.marginalT t)
  · rw [← M.conditional_density]
    exact (div_eq_div_iff hsupport.2.2.2.2.2.1.ne' (mul_pos hsupport.2.2.2.2.1 hsupport.2.2.2.2.2.1).ne').mpr (by ring)
  obtain ⟨hp,_,_,hdt,hd,ht,_⟩ := hsupport
  apply (div_eq_div_iff (mul_pos hd ht).ne' (mul_pos hp hdt).ne').mpr
  calc
    _ = M.prior η * (M.posteriorDT d t η * M.jointData (d,t)) := by ring
    _ = (M.posteriorD d η * M.marginalD d) * (M.posteriorT t η * M.marginalT t) := by
      rw [M.bayesD,M.bayesT,M.bayesDT]; ring
    _ = _ := by ring
