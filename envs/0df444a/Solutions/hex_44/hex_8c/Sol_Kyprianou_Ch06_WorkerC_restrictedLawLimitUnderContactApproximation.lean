-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.restrictedLawLimitUnderContactApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:23:21.323931+00:00
-- url     : https://prove2.me/submissions/17ca24a8-0291-42c5-a1cb-d7ddd9237531

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

/-- Restricted law factorisations pass to almost sure limits even when
the restricting events vary and only eventually agree pointwise. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Nat → Omega → E) (V Z : Omega → E)
    (hY : ∀ n, Measurable (Y n)) (hV : Measurable V) (hZ : Measurable Z)
    (D : Nat → Set Omega) (A : Set Omega)
    (hD : ∀ n, MeasurableSet (D n)) (hA : MeasurableSet A)
    (hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A)
    (hLimit : ∀ᵐ w ∂P, w ∈ A → Tendsto (fun n => Y n w) atTop (nhds (V w)))
    (hLaw : ∀ n, (P.restrict (D n)).map (Y n) = P (D n) • P.map Z) :
    (P.restrict A).map V = P A • P.map Z := by
  classical
  letI : IsFiniteMeasure (P A • P.map Z) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hZ MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
    exact measure_lt_top P A
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g (n : Nat) : Omega → Real := (D n).indicator (fun w => f (Y n w))
  let v : Omega → Real := A.indicator (fun w => f (V w))
  have hg (n : Nat) : Measurable (g n) :=
    (f.continuous.measurable.comp (hY n)).indicator (hD n)
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => g n w) atTop (nhds (v w)) := by
    filter_upwards [hEvents,hLimit] with w he hl
    by_cases hw : w ∈ A
    · have heq : ∀ᶠ n in atTop, g n w = f (Y n w) := by
        filter_upwards [he] with n hn
        exact indicator_of_mem (hn.mpr hw) _
      have hv : v w = f (V w) := indicator_of_mem hw _
      rw [hv]
      exact ((f.continuous.tendsto (V w)).comp (hl hw)).congr' (heq.mono fun _ h => h.symm)
    · have heq : ∀ᶠ n in atTop, g n w = 0 := by
        filter_upwards [he] with n hn
        exact indicator_of_notMem (fun h => hw (hn.mp h)) _
      have hv : v w = 0 := indicator_of_notMem hw _
      rw [hv]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
  have hInt := tendsto_integral_of_dominated_convergence (μ := P)
    (F := g) (f := v) (fun _ => ‖f‖)
    (fun n => (hg n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun w => by
      by_cases hw : w ∈ D n
      · rw [show g n w = f (Y n w) from indicator_of_mem hw _]
        exact f.norm_coe_le_norm _
      · rw [show g n w = 0 from indicator_of_notMem hw _,norm_zero]
        exact norm_nonneg _) hlim
  have hmass := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    atTop hA hD hEvents
  have hmassR := (ENNReal.tendsto_toReal (measure_ne_top P A)).comp hmass
  have hEq (n : Nat) : (∫ w, g n w ∂P) =
      (P (D n)).toReal * (∫ e, f e ∂P.map Z) := by
    dsimp only [g]
    rw [integral_indicator (hD n),
      ← integral_map (hY n).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      hLaw n,integral_smul_measure,smul_eq_mul]
  have hR := hmassR.mul (tendsto_const_nhds (x := ∫ e, f e ∂P.map Z))
  have he : (∫ w, v w ∂P) = (P A).toReal * (∫ e, f e ∂P.map Z) :=
    tendsto_nhds_unique hInt (hR.congr' (Eventually.of_forall fun n => (hEq n).symm))
  rw [integral_map hV.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    ← integral_indicator hA,integral_smul_measure,smul_eq_mul]
  exact he
