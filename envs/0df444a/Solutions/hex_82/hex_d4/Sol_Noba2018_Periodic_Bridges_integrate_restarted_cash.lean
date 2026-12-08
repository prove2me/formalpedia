-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.integrate_restarted_cash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:58:06.707379+00:00
-- url     : https://prove2.me/submissions/ac72ddc8-37a2-4267-9c36-684b17052d57

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false

theorem solution {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (ν : Measure Z) [SFinite ν] (K : Measure ℝ)
    (H : Ω → ℝ≥0 × ℝ × Bool) (Y : Ω → Z) (hmH : Measurable H) (hmY : Measurable Y)
    (hP : P.map (fun w => (H w,Y w)) = (P.map H).prod ν)
    (q b : ℝ)
    (hK : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ y, F y ∂K) = ∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
        F (H w).2.1 ∂P)
    (G : ℝ × Z → ℝ≥0∞) (hmG : Measurable G) :
    (∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
        G (min b (H w).2.1,Y w) ∂P) =
      ∫⁻ y, (∫⁻ z, G (min b y,z) ∂ν) ∂K := by
  let I := ℝ≥0 × ℝ × Bool
  let W (h : I) := if h.2.2 then ENNReal.ofReal (Real.exp (-q*(h.1 : ℝ))) else 0
  let f (z : I × Z) := W z.1 * G (min b z.1.2.1,z.2)
  let F (y : ℝ) := ∫⁻ z, G (min b y,z) ∂ν
  have hw : Measurable W := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_snd.comp measurable_snd) (measurableSet_singleton true)
    · exact (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).exp.ennreal_ofReal
  have hf : Measurable f := (hw.comp measurable_fst).mul (hmG.comp
    ((measurable_const.min (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd))
  have hFm : Measurable F := (hmG.comp
    ((measurable_const.min measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hu (h : I) : Measurable (fun z => G (min b h.2.1,z)) :=
    hmG.comp (measurable_const.prodMk measurable_id)
  have hFI : ∀ h : I, (∫⁻ z, f (h,z) ∂ν) = W h * F h.2.1 :=
    fun h => lintegral_const_mul (μ := ν) (W h) (hu h)
  calc
    _ = ∫⁻ z, f z ∂(P.map H).prod ν := by
      rw [← hP,lintegral_map hf (hmH.prodMk hmY)]
    _ = ∫⁻ h, W h*F h.2.1 ∂P.map H := by rw [lintegral_prod _ hf.aemeasurable]; simp_rw [hFI]; rfl
    _ = ∫⁻ w, W (H w)*F (H w).2.1 ∂P := by
      have h : Measurable (fun h : I => W h*F h.2.1) :=
        hw.mul (hFm.comp (measurable_fst.comp measurable_snd))
      exact lintegral_map h hmH
    _ = _ := (hK F hFm).symm
