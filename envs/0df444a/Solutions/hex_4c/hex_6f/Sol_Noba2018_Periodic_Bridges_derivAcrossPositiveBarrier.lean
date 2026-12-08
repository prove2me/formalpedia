-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.derivAcrossPositiveBarrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:41:17.09148+00:00
-- url     : https://prove2.me/submissions/d686b33d-f6bb-406d-97e4-0ef0a702fc55

import Mathlib.Analysis.Calculus.FDeriv.Extend
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (b : ℝ) (hb : 0 < b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (h : ∀ x > 0, x ≠ b → HasDerivAt f (g x) x) :
    ∀ x > 0, HasDerivAt f (g x) x := by
  intro x hx
  by_cases hx' : x = b
  · subst x
    have hf0 : ContinuousAt f b := (hf b hb).continuousAt (Ioi_mem_nhds hb)
    have hg0 : ContinuousAt g b := (hg b hb).continuousAt (Ioi_mem_nhds hb)
    have hR : DifferentiableOn ℝ f (Ioi b) := fun y hy =>
      (h y (hb.trans hy) hy.ne').differentiableAt.differentiableWithinAt
    have hL : DifferentiableOn ℝ f (Ioo 0 b) := fun y hy =>
      (h y hy.1 hy.2.ne).differentiableAt.differentiableWithinAt
    have hm : Ioo (0 : ℝ) b ∈ 𝓝[<] b :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)) self_mem_nhdsWithin
    have tR : Tendsto (fun y => deriv f y) (𝓝[>] b) (𝓝 (g b)) :=
      ((hg0.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin (a:=b) (s:=Ioi b)] with y hy
        exact (h y (hb.trans hy) hy.ne').deriv.symm))
    have tL : Tendsto (fun y => deriv f y) (𝓝[<] b) (𝓝 (g b)) :=
      ((hg0.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [hm] with y hy
        exact (h y hy.1 hy.2.ne).deriv.symm))
    have HR := hasDerivWithinAt_Ici_of_tendsto_deriv hR hf0.continuousWithinAt
      self_mem_nhdsWithin tR
    have HL := hasDerivWithinAt_Iic_of_tendsto_deriv hL hf0.continuousWithinAt hm tL
    have HU := HL.union HR
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at HU
  · exact h x hx hx'
