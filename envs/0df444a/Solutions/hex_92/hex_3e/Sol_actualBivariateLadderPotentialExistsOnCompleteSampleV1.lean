-- Prove2me | solution 1 for actualBivariateLadderPotentialExistsOnCompleteSampleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:41:01.673338+00:00
-- url     : https://prove2.me/submissions/53f3d9dc-fb0c-4854-ab70-94547a1ffc7d

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w)) :
    ∃ U : Measure (NNReal × ℝ), ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume := by
  obtain ⟨I,H,K,hmI,hmH,hmK,hVersion,hDef,hLaw⟩ :=
    actualBivariateLadderKernelMeasurableV1 P X L hX hLm hMono
  let f : ℝ × ℝ → NNReal × ℝ := fun z => (z.1.toNNReal,z.2)
  have hf : Measurable f := (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  let μ := ((volume : Measure ℝ).restrict (Ici 0)).bind K
  refine ⟨μ.map f,?_⟩
  intro B hB
  rw [Measure.map_apply hf hB, Measure.bind_apply (hB.preimage hf) hmK.aemeasurable]
  apply lintegral_congr
  intro t
  rw [hLaw t _ (hB.preimage hf)]
  simp [f,preimage]
