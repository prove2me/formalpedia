-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.common_law_of_almost_sure_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:23:14.433038+00:00
-- url     : https://prove2.me/submissions/2cb04e47-7a01-40ce-8669-770163b3612c

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [HasOuterApproxClosed E] [BorelSpace E]
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (Y : ℕ → Ω → E) (Z : Ω → E) (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hLaw : ∀ n, P.map (Y n) = ν)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n => Y n w) atTop (𝓝 (Z w))) :
    P.map Z = ν := by
  letI : IsFiniteMeasure (P.map Z) := Measure.isFiniteMeasure_map P Z
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hZ.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hD : Tendsto (fun n => ∫ w, f (Y n w) ∂P) atTop (𝓝 (∫ w, f (Z w) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hY n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (fun w => f.norm_coe_le_norm _)) ?_
    exact hlim.mono (fun w hw => (f.continuous.tendsto (Z w)).comp hw)
  have he (n : ℕ) : (∫ w, f (Y n w) ∂P) = ∫ y, f y ∂ν := by
    rw [← hLaw n,integral_map (hY n).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  simp_rw [he] at hD
  exact tendsto_nhds_unique hD tendsto_const_nhds
