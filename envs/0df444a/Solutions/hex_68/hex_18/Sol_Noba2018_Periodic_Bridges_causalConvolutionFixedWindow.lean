-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionFixedWindow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:16:17.099651+00:00
-- url     : https://prove2.me/submissions/8e6b9098-9081-4ab9-a3ab-bd9270bc2034

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem solution (U ρ : ℝ → ℝ) (s : ℝ)
    (hU : Continuous U) (hZero : ∀ t ≤ 0, U t = 0)
    (hρ : ContinuousOn ρ (Ici 0)) (hs : 0 < s) :
    ∀ y ≤ 0,
      IntegrableOn (fun u => ρ u*U (s+y-u)) (Ioo 0 s) ∧
      (∫ u in Ioo (0:ℝ) (s+y), ρ u*U (s+y-u)) =
        ∫ u in Ioo (0:ℝ) s, ρ u*U (s+y-u) := by
  intro y hy
  let f (u : ℝ) := ρ u*U (s+y-u)
  have hc : ContinuousOn f (Icc 0 s) :=
    (hρ.mono fun _ hu => hu.1).mul (hU.comp (continuous_const.sub continuous_id)).continuousOn
  have hi : IntegrableOn f (Ioo 0 s) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨hi,?_⟩
  let T := Ioo (0:ℝ) (s+y)
  have hT : T ⊆ Ioo (0:ℝ) s := Ioo_subset_Ioo_right (by linarith)
  change ∫ u in T, f u = ∫ u in Ioo (0:ℝ) s, f u
  have H : Set.EqOn (T.indicator f) f (Ioo (0:ℝ) s) := by
    intro u hu
    by_cases h : u ∈ T
    · exact indicator_of_mem h _
    · have h' : s+y ≤ u := le_of_not_gt (fun hlt => h ⟨hu.1,hlt⟩)
      simp [indicator_of_notMem h,f,hZero _ (sub_nonpos.mpr h')]
  rw [← setIntegral_congr_fun measurableSet_Ioo H,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hT]
