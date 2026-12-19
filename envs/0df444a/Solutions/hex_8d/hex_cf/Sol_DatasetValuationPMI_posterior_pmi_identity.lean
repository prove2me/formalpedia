-- Prove2me | solution 1 for DatasetValuationPMI.posterior_pmi_identity
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:25:32.407752+00:00
-- url     : https://prove2.me/submissions/60d6e253-eb6d-40de-b567-0c46ddb8a374

import Mathlib
import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian
open MeasureTheory DatasetValuationPMI

theorem solution
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t) :
    pointwiseMutualInformation M d t = posteriorPMIScore M η d t := by
  unfold pointwiseMutualInformation posteriorPMIScore
  apply congrArg Real.log
  obtain ⟨hp,_,_,hdt,hd,ht,_⟩ := hsupport
  apply (div_eq_div_iff (mul_pos hd ht).ne' (mul_pos hp hdt).ne').mpr
  calc
    _ = M.prior η * (M.posteriorDT d t η * M.jointData (d,t)) := by ring
    _ = (M.posteriorD d η * M.marginalD d) * (M.posteriorT t η * M.marginalT t) := by
      rw [M.bayesD,M.bayesT,M.bayesDT]; ring
    _ = _ := by ring
