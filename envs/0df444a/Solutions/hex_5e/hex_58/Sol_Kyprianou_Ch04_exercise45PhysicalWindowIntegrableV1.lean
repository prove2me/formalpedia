-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45PhysicalWindowIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:04.938903+00:00
-- url     : https://prove2.me/submissions/0e209d06-c747-476a-a261-c5b3e9a2e5b6

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Theorems.hex_49.hex_e5.Thm_Kyprianou_Ch04_actualRetainedFiniteAtomsAEV1
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The physical mark is pathwise integrable on every window bounded away from zero. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (X L : NNReal → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hL : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t →
      Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds (L t w)))
    (hN : ∀ᵐ w ∂P, N.N w = Kyprianou.Ch04.pathJumpMeasure X L w)
    (e : ℝ) (he : 0 < e) :
    ∀ᵐ w ∂P, ∀ T : NNReal, ∀ B : Set ℝ, B ⊆ {x : ℝ | e < |x|} →
      IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ B)
        (Kyprianou.Ch04.pathJumpMeasure X L w) := by
  filter_upwards [Kyprianou.Ch04.actualRetainedFiniteAtomsAEV1 P ν hν N X L
    hX hL hN e he,hN] with w hw hn
  intro T B hB
  obtain ⟨S,_,hS⟩ := hw T
  have hi : IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e < |x|})
      (N.N w) := by
    unfold IntegrableOn
    rw [hS]
    exact integrable_finsetSum_measure.mpr (fun i _ => integrable_dirac (by simp))
  rw [← hn]
  exact hi.mono_set (Set.prod_mono subset_rfl hB)
