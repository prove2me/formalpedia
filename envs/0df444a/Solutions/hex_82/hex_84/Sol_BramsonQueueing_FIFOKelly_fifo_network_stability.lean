-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.fifo_network_stability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:49:17.311519+00:00
-- url     : https://prove2.me/submissions/574dda4d-8d32-4e50-a6f0-e9f6cb9a7b4e

import Theorems.hex_4d.hex_2e.Thm_BramsonQueueing_FIFOKelly_Harris_invariant_of_drift
import Theorems.hex_3d.hex_62.Thm_BramsonQueueing_FIFOKelly_Harris_recurrent_of_drift
import Theorems.hex_49.hex_3f.Thm_BramsonQueueing_FIFOKelly_Network_moment_drift

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
open BramsonQueueing.FIFOKelly

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hf : ∀ x : S, ∀ k,
      N.discipline (N.coordinates x).val k =
        if (((N.coordinates x).val.jobs.find?
          (fun q => N.parameters.data.p q.1 = N.parameters.data.p k)).map Prod.fst) = some k
        then 1 else 0)
    (hk : ∀ k l, N.parameters.data.p k = N.parameters.data.p l →
      N.parameters.data.m k = N.parameters.data.m l)
    (hs : ∀ j, (∑ k, if N.parameters.data.p k = j then
      N.parameters.data.m k * (∑ l,
        (∑' n : ℕ, (N.parameters.data.P.transpose ^ n) k l) * N.parameters.data.lam l)
      else 0) < 1)
    (hp : ∀ κ : ℝ, 0 < κ →
      let A : Set S := {x | stateSize (N.coordinates x).val ≤ κ}
      A.Nonempty ∧ MeasurableSet A ∧
      ∃ a : Measure ℝ≥0, IsProbabilityMeasure a ∧ a {0} = 0 ∧
        ∃ ν : Measure S, ν ≠ 0 ∧ ∀ x ∈ A, ∀ B, MeasurableSet B →
          ν B ≤ ∫⁻ t, N.process.transition t x B ∂a) :
    (∃ φ : Measure S, φ ≠ 0 ∧ SigmaFinite φ ∧
      ∀ B, MeasurableSet B → 0 < φ B → ∀ x,
        ∀ᵐ ω ∂N.process.probability,
          (∫⁻ t : ℝ in Ici 0, B.indicator (fun _ => (1 : ℝ≥0∞))
            (N.process.path x (Real.toNNReal t) ω)) = ⊤) ∧
    (∃ π : Measure S, IsProbabilityMeasure π ∧
      ∀ t B, MeasurableSet B → π B = ∫⁻ x, N.process.transition t x B ∂π) := by
  obtain ⟨hmom, hdrift⟩ := Network.moment_drift N hf hk hs
  have hV0 : ∀ x, 0 ≤ nsize N x := by
    intro x
    unfold nsize stateSize
    positivity
  have hp' : ∀ κ : ℝ, 0 < κ → Petite N.process {x | nsize N x ≤ κ} := fun κ hκ => hp κ hκ
  exact ⟨Harris.recurrent_of_drift N.process (nsize N) hV0 hp' hdrift,
    Harris.invariant_of_drift N.process (nsize N) hV0 hp' hmom hdrift⟩
