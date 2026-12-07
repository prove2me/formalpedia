-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.scalar_right_derivative_integrates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:18:17.095758+00:00
-- url     : https://prove2.me/submissions/82b1289a-b9d6-42d9-bf73-6d45bfe68950

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology

theorem solution
    (F G : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (hGmeas : StronglyMeasurable G)
    (hGint : ∀ t ∈ Icc a b, IntervalIntegrable G volume a t)
    (hGright : ∀ t ∈ Ico a b, ContinuousWithinAt G (Ici t) t)
    (hDer : ∀ t ∈ Ico a b, HasDerivWithinAt F (G t) (Ici t) t) :
    F b - F a = ∫ s in a..b, G s := by

  let I (t : ℝ) := ∫ s in a..t, G s
  have hI : ContinuousOn I (Icc a b) := by
    have H := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff').mp (hGint b ⟨hab,le_rfl⟩))
    simpa [I,uIcc_of_le hab] using H
  have hID (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt I (G t) (Ici t) t := by
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (t := Ioi t) (hGint t ⟨ht.1,ht.2.le⟩) hGmeas.stronglyMeasurableAtFilter
      ((hGright t ht).mono Ioi_subset_Ici_self)
  have he := constant_of_has_deriv_right_zero (hF.sub hI)
    (fun t ht => by simpa using (hDer t ht).sub (hID t ht)) b ⟨hab,le_rfl⟩
  change F b - I b = F a - I a at he
  have ha : I a = 0 := by simp [I]
  rw [ha,sub_zero] at he
  linarith
