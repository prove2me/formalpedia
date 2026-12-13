-- Prove2me | solution 1 for RefractedLevy2010.Bridges.causalConvolutionContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:26:13.723603+00:00
-- url     : https://prove2.me/submissions/821c5673-576d-47f8-9675-e0373c82977e

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Real.Lemmas

open MeasureTheory Set

theorem solution (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, f s * g (x - s)) (Ici 0) := by
  let f' : ℝ → ℝ := fun x => f (max 0 x)
  let g' : ℝ → ℝ := fun x => g (max 0 x)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_const.max continuous_id) (fun x => mem_Ici.mpr (le_max_left (0 : ℝ) x))
  have hg' : Continuous g' :=
    hg.comp_continuous (continuous_const.max continuous_id) (fun x => mem_Ici.mpr (le_max_left (0 : ℝ) x))
  let F : ℝ → ℝ → ℝ := fun x s => f' s * g' (x-s)
  have hF : Continuous (Function.uncurry F) :=
    (hf'.comp continuous_snd).mul (hg'.comp (continuous_fst.sub continuous_snd))
  have hI : Continuous (fun x : ℝ => ∫ s in (0 : ℝ)..x, F x s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_id
  refine hI.continuousOn.congr (fun x hx => ?_)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hx] at hs
  simp only [F, f', g', max_eq_right hs.1, max_eq_right (sub_nonneg.mpr hs.2)]
