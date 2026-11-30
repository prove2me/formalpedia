-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.epochHeightIndependenceOfAELimitsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:29:49.30684+00:00
-- url     : https://prove2.me/submissions/7c3c2de7-ddea-4771-8ea3-d5c6d4f56add

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
set_option autoImplicit false

/-- Independence of two real epoch-height pairs survives almost-sure joint limits. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (F G : Nat → Omega → Real × Real)
    (f g : Omega → Real × Real)
    (hF : ∀ n, AEMeasurable (F n) P) (hG : ∀ n, AEMeasurable (G n) P)
    (hi : ∀ n, IndepFun (F n) (G n) P)
    (hf : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (f w)))
    (hg : ∀ᵐ w ∂P, Tendsto (fun n => G n w) atTop (𝓝 (g w))) :
    IndepFun f g P := by
  have hmf := aemeasurable_of_tendsto_metrizable_ae' hF hf
  have hmg := aemeasurable_of_tendsto_metrizable_ae' hG hg
  let A (n : Nat) : ProbabilityMeasure (Real × Real) :=
    ⟨P.map (F n), Measure.isProbabilityMeasure_map (hF n)⟩
  let B (n : Nat) : ProbabilityMeasure (Real × Real) :=
    ⟨P.map (G n), Measure.isProbabilityMeasure_map (hG n)⟩
  let a : ProbabilityMeasure (Real × Real) :=
    ⟨P.map f, Measure.isProbabilityMeasure_map hmf⟩
  let b : ProbabilityMeasure (Real × Real) :=
    ⟨P.map g, Measure.isProbabilityMeasure_map hmg⟩
  have ha : Tendsto A atTop (𝓝 a) :=
    (tendstoInDistribution_of_ae_tendsto hF hmf hf).tendsto
  have hb : Tendsto B atTop (𝓝 b) :=
    (tendstoInDistribution_of_ae_tendsto hG hmg hg).tendsto
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto (a,b)).comp
    (ha.prodMk_nhds hb)
  let J (n : Nat) (w : Omega) := (F n w,G n w)
  let j (w : Omega) := (f w,g w)
  have hJ (n : Nat) : AEMeasurable (J n) P := (hF n).prodMk (hG n)
  have hj : AEMeasurable j P := hmf.prodMk hmg
  have hlim : ∀ᵐ w ∂P, Tendsto (fun n => J n w) atTop (𝓝 (j w)) := by
    filter_upwards [hf,hg] with w hfw hgw
    exact hfw.prodMk_nhds hgw
  have h := (tendstoInDistribution_of_ae_tendsto hJ hj hlim).tendsto
  have heq : (fun n => (⟨P.map (J n), Measure.isProbabilityMeasure_map (hJ n)⟩ :
      ProbabilityMeasure ((Real × Real) × (Real × Real)))) =
      fun n => (A n).prod (B n) := by
    funext n
    exact Subtype.ext ((hi n).map_prod_eq_prod_map_map (hF n) (hG n))
  rw [heq] at h
  apply (indepFun_iff_map_prod_eq_prod_map_map hmf hmg).mpr
  exact congrArg (fun mu : ProbabilityMeasure ((Real × Real) × (Real × Real)) =>
    (mu : Measure ((Real × Real) × (Real × Real)))) (tendsto_nhds_unique h hprod)
