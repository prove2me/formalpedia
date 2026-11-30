-- Prove2me | solution 1 for Kyprianou.Ch04.finiteBandSharedSampledMartingalesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:32.611973+00:00
-- url     : https://prove2.me/submissions/61234b02-89ea-471a-96b9-05ec1a3ac744

import Theorems.hex_10.hex_8b.Thm_Kyprianou_Ch02_completedPoissonFiltrationExistsGeneralV1
import Theorems.hex_89.hex_e1.Thm_Kyprianou_Ch02_compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open LevyStochCalc.Poisson MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
/-- All deterministic finite-band compensated processes are martingales on the same sampled time filtration. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : ℕ → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hf : ∀ i, ν (B i) < ⊤) (hi : ∀ i, Integrable (fun x : ℝ => x) (ν.restrict (B i)))
    (s : ℕ → NNReal) (hs : Monotone s) :
    ∃ F : Filtration ℕ inferInstance, ∀ i, Martingale
      (fun j w => (∫ z in Ioc (0:ℝ) (s j:ℝ) ×ˢ B i, z.2 ∂(N.N w)) -
        (s j:ℝ) * ∫ x in B i, x ∂ν) F P := by
  obtain ⟨G,hG⟩ := Kyprianou.Ch02.completedPoissonFiltrationExistsGeneralV1 P ν N
  let F : Filtration ℕ inferInstance := {
    seq := fun k => G (s k)
    mono' := fun _ _ h => G.mono (hs h)
    le' := fun _ => G.le _ }
  refine ⟨F,fun i => ?_⟩
  have h := Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1
    P ν N (B i) (hB i) (hf i) (hi i) G hG
  unfold Martingale at h ⊢
  exact ⟨fun j => h.1 (s j),fun j k hjk => h.2 (s j) (s k) (hs hjk)⟩
