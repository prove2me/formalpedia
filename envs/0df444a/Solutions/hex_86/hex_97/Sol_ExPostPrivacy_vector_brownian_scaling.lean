-- Prove2me | solution 1 for ExPostPrivacy.vector_brownian_scaling
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:12:40.72972+00:00
-- url     : https://prove2.me/submissions/6a09661d-de8a-4ff3-b6f8-9e931751b79a

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem eq_path_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X μ) (hY : IsBrownianReal Y μ)
    (mX : Measurable (fun w t => X t w)) (mY : Measurable (fun w t => Y t w)) :
    μ.map (fun w t => X t w) = μ.map (fun w t => Y t w) := by
  refine (map_eq_iff_forall_finset_map_restrict_eq (X := X) (Y := Y)
    mX.aemeasurable mY.aemeasurable).mpr (fun I => ?_)
  exact (hX.hasLaw I).map_eq.trans (hY.hasLaw I).map_eq.symm

theorem solution {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ) (C : ℝ≥0) (hC : 0 < C) :
    μ.map (fun w t => Real.sqrt C • B (t / C) w) = μ.map (fun w t => B t w) := by
  have hprob := hB.1
  let F := fun (_ : Fin d) (z : ℝ≥0 → ℝ) (t : ℝ≥0) => Real.sqrt C * z (t/C)
  have hF (i : Fin d) : Measurable (F i) := by unfold F;fun_prop
  let X := fun (i : Fin d) (t : ℝ≥0) (w : Ω) => B t w i
  let Y := fun (i : Fin d) (t : ℝ≥0) (w : Ω) => Real.sqrt C * B (t/C) w i
  have mX (i : Fin d) : Measurable (fun w t => X i t w) := by
    apply measurable_pi_lambda
    intro t
    have h : Measurable (B t) := hB.2.1.comp (measurable_const.prodMk measurable_id)
    exact (measurable_pi_apply i).comp h
  have mY (i : Fin d) : Measurable (fun w t => Y i t w) := (hF i).comp (mX i)
  have hl (i : Fin d) : μ.map (fun w t => Y i t w) = μ.map (fun w t => X i t w) := by
    have hy : IsBrownianReal (Y i) μ := by
      simpa only [Y, NNReal.coe_inv, Real.sqrt_inv,inv_inv,div_eq_inv_mul] using
        (hB.2.2.1 i).smul (inv_ne_zero hC.ne')
    exact eq_path_law hy (hB.2.2.1 i) (mY i) (mX i)
  have hi : iIndepFun (fun i w t => Y i t w) μ := hB.2.2.2.comp F hF
  have hj : iIndepFun (fun i w t => X i t w) μ := hB.2.2.2
  have h : μ.map (fun w i t => Y i t w) = μ.map (fun w i t => X i t w) := by
    exact (hi.map_fun_eq_pi_map (fun i => (mY i).aemeasurable)).trans
      ((congrArg Measure.pi (funext hl)).trans
        (hj.map_fun_eq_pi_map (fun i => (mX i).aemeasurable)).symm)
  let transpose := fun (z : Fin d → ℝ≥0 → ℝ) t i => z i t
  have hm : Measurable transpose := by unfold transpose;fun_prop
  have he := congrArg (Measure.map transpose) h
  rw [Measure.map_map hm (measurable_pi_lambda _ mY),
      Measure.map_map hm (measurable_pi_lambda _ mX)] at he
  exact he
