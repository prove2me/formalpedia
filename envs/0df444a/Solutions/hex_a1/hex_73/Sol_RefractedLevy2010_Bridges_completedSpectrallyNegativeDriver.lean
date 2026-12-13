-- Prove2me | solution 1 for RefractedLevy2010.Bridges.completedSpectrallyNegativeDriver
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.399946+00:00
-- url     : https://prove2.me/submissions/539e75d8-d257-498b-ac26-7636a251a9f4

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (𝓕' : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (Y : SpectrallyNegativeLevy P.completion 𝓕'),
      Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.ψ = X.ψ ∧ Y.drift = X.drift := by
  let Ω' := NullMeasurableSpace Ω P
  letI : MeasurableSpace Ω' := NullMeasurableSpace.instMeasurableSpace
  let Q : Measure Ω' := P.completion
  let j (ω : Ω') : Ω := ω
  have hId : Measurable j := fun _ h => h.nullMeasurableSet
  let G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') :=
    ⟨𝓕.seq,fun _ _ hs => 𝓕.mono hs,fun s A h => (𝓕.le s A h).nullMeasurableSet⟩
  have hP : Q.map j = P := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hQ : IsProbabilityMeasure Q := ⟨X.isProbability.measure_univ⟩
  let Y : SpectrallyNegativeLevy Q G := {
    X := fun s ω => X.X s (j ω)
    c := X.c
    σ := X.σ
    ν := X.ν
    isProbability := hQ
    σ_nonneg := X.σ_nonneg
    ν_Ici := X.ν_Ici
    ν_integrable := X.ν_integrable
    X_zero := fun ω => X.X_zero (j ω)
    rightCont := fun ω => X.rightCont (j ω)
    leftLim := fun ω => X.leftLim (j ω)
    noPosJumps := fun ω => X.noPosJumps (j ω)
    adapted := fun s => X.adapted s
    indepIncrements := fun s t hst => X.indepIncrements s t hst
    stationaryIncrements := by
      intro s t hst
      let f (ω : Ω) := X.X t ω-X.X s ω
      let g (ω : Ω) := X.X (t-s) ω
      have hm (u : ℝ≥0) : Measurable (X.X u) := (X.adapted u).mono (𝓕.le u) le_rfl
      have hf : Measurable f := (hm t).sub (hm s)
      have hg : Measurable g := hm (t-s)
      refine ⟨(hf.comp hId).aemeasurable,(hg.comp hId).aemeasurable,?_⟩
      change Q.map (f ∘ j) = Q.map (g ∘ j)
      rw [← Measure.map_map hf hId,← Measure.map_map hg hId,hP]
      exact (X.stationaryIncrements s t hst).map_eq
    laplace := by
      intro t θ hθ
      let f : Ω → ℝ := fun ω => Real.exp (θ * X.X t ω)
      have hf : Measurable f := (measurable_const.mul
        ((X.adapted t).mono (𝓕.le t) le_rfl)).exp
      have hL := X.laplace t θ hθ
      refine ⟨?_ ,?_⟩
      · apply (integrable_map_measure hf.aestronglyMeasurable hId.aemeasurable).1
        rw [hP]
        exact hL.1
      · have he := integral_map (μ := Q) hId.aemeasurable hf.aestronglyMeasurable
        rw [hP] at he
        exact he.symm.trans hL.2 }
  exact ⟨G,Y,rfl,rfl,rfl,rfl⟩
