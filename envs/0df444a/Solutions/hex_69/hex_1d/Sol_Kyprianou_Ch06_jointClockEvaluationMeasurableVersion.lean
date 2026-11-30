-- Prove2me | solution 1 for Kyprianou.Ch06.jointClockEvaluationMeasurableVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:02:28.337685+00:00
-- url     : https://prove2.me/submissions/5095317a-4a57-4a88-9156-b54f09eea28c

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A measurable version of time evaluation under any independent clock law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure NNReal) [IsProbabilityMeasure Q]
    (d : Nat) (X : NNReal → Omega → (Fin d → Real))
    (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ i t, ContinuousWithinAt
      (fun s => X s w i) (Set.Ici t) t)
    (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal)
    (hi : ∀ k, Measurable (idx k))
    (hg : ∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t)) :
    ∃ F : NNReal × Omega → (Fin d → Real), Measurable F ∧
      ∀ᵐ z ∂Q.prod P, F z = X z.1 z.2 := by
  let A : Nat → NNReal × Omega → (Fin d → Real) :=
    fun k z => X (grid k (idx k z.1)) z.2
  have hm (k : Nat) : Measurable (A k) := by
    exact (measurable_from_prod_countable_right
      (f := fun z : Nat × Omega => X (grid k z.1) z.2)
      (fun n => hX (grid k n))).comp
      (((hi k).comp measurable_fst).prodMk measurable_snd)
  have hpath : ∀ᵐ z : NNReal × Omega ∂Q.prod P, ∀ i t,
      ContinuousWithinAt (fun s => X s z.2 i) (Set.Ici t) t :=
    measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually hRC
  have hlim : ∀ᵐ z ∂Q.prod P, Tendsto (fun k => A k z) atTop (𝓝 (X z.1 z.2)) := by
    filter_upwards [hpath] with z hz
    apply tendsto_pi_nhds.mpr
    intro i
    exact (hz i z.1).tendsto.comp (hg z.1)
  have hmeas := aemeasurable_of_tendsto_metrizable_ae'
    (fun k => (hm k).aemeasurable) hlim
  exact ⟨hmeas.mk _, hmeas.measurable_mk, hmeas.ae_eq_mk.symm⟩
