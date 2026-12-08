-- Prove2me | solution 1 for Noba2018.Periodic.observation_increment_map_restrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:03:45.599472+00:00
-- url     : https://prove2.me/submissions/094eedd0-7963-4282-89f6-3a2dd25dd074

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- The actual observation increment has its Poisson law even when the measure
is restricted to any event in the joint earlier filtration. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    (P.restrict A).map (fun ω => count T t ω - count T s ω) =
      P A • poissonMeasure (Real.toNNReal r * (t-s)) := by
  obtain ⟨_,_,_,hc,hN,_,hF⟩ := hT
  let j := fun ω => (L.X t ω-L.X s ω, count T t ω-count T s ω)
  let k := fun ω => count T t ω-count T s ω
  have hmK : Measurable k := hN.measurable.sub hN.measurable
  have hLaw : P.map k = poissonMeasure (Real.toNNReal r * (t-s)) := by
    simpa [k, add_tsub_cancel_of_le hst] using hc.increment_poisson s (t-s)
  change (P.restrict A).map k = P A • poissonMeasure (Real.toNNReal r * (t-s))
  ext1 B hB
  have hkB : MeasurableSet[MeasurableSpace.comap j inferInstance] (k ⁻¹' B) :=
    ⟨Prod.snd ⁻¹' B, measurable_snd hB, rfl⟩
  have hEq : P (k ⁻¹' B ∩ A) = P (k ⁻¹' B) * P A :=
    ((Indep_iff _ _ P).1 (hF s t hst)) _ _ hkB hA
  rw [Measure.map_apply hmK hB, Measure.restrict_apply (hmK hB), hEq,
    Measure.smul_apply, smul_eq_mul, ← hLaw, Measure.map_apply hmK hB, mul_comm]


