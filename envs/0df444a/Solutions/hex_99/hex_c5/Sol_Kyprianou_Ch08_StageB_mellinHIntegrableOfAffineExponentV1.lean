-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.mellinHIntegrableOfAffineExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:11.836263+00:00
-- url     : https://prove2.me/submissions/88201b8f-a125-4ee9-a922-2e8e18ce2113

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set Topology
open scoped Topology
set_option autoImplicit false

theorem solution (A : ℝ → ℝ) (x b ν : ℝ) (hxb : x < b) (hν : 0 < ν)
    (hAc : ContinuousOn A (Ici (0 : ℝ)))
    (hLarge : ∃ C T : ℝ, ∀ u ≥ T, b*u + C ≤ A u) :
    IntegrableOn (fun u : ℝ => Real.exp (x*u - A u) * u^(ν-1)) (Ioi (0 : ℝ)) := by
  obtain ⟨C,T,hC⟩ := hLarge
  let S : ℝ := max T 0
  let B : ℝ → ℝ := fun u => A u - b*u
  have hcB : ContinuousOn B (Icc 0 S) :=
    (hAc.mono fun _ h => h.1).sub ((continuous_const.mul continuous_id).continuousOn)
  obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn hcB).bddBelow
  let E := min C D
  have hE (u : ℝ) (hu : 0 < u) : b*u + E ≤ A u := by
    by_cases h : u ≤ S
    · have h' : D ≤ B u := hD ⟨u, ⟨hu.le,h⟩,rfl⟩
      dsimp [B] at h'
      linarith [min_le_right C D]
    · have h' := hC u ((le_max_left T 0).trans (le_of_not_ge h))
      linarith [min_le_left C D]
  let K := fun u : ℝ => Real.exp (x*u-A u) * u^(ν-1)
  have hKcont : ContinuousOn K (Ioi (0 : ℝ)) := by
    unfold K
    have hc : ContinuousOn (fun u : ℝ => x * u - A u) (Ioi 0) :=
      (continuous_const.mul continuous_id).continuousOn.sub
        (hAc.mono fun u h => (show 0 < u from h).le)
    exact ((Real.continuous_exp.comp_continuousOn hc)).mul
      (continuousOn_id.rpow_const (fun u h => Or.inl (show 0 < u from h).ne'))
  have hKmeas := (hKcont.aemeasurable (μ := volume) measurableSet_Ioi).aestronglyMeasurable
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := ν-1) (b := b-x) (by linarith) zero_lt_one (sub_pos.mpr hxb)
  apply (hI.const_mul (Real.exp (-E))).mono' hKmeas
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
  have hnon : 0 ≤ u^(ν-1) := Real.rpow_nonneg hu.le _
  change ‖Real.exp (x*u-A u) * u^(ν-1)‖ ≤ Real.exp (-E)*(u^(ν-1)*Real.exp (-(b-x) * u^(1 : ℝ)))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hnon), Real.rpow_one,
    mul_comm (u^(ν-1)), ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hE u hu])) hnon
