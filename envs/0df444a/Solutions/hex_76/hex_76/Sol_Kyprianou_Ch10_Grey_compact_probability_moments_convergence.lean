-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compact_probability_moments_convergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:19:02.882304+00:00
-- url     : https://prove2.me/submissions/eaed8c79-5909-47cd-bf5a-12464d44cc62

import Theorems.hex_ae.hex_1a.Thm_Kyprianou_Ch10_Grey_compact_probability_moments_unique
import Mathlib.MeasureTheory.Measure.Prokhorov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

theorem solution {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X] 
    (g : C(X,ℝ)) (hg : Function.Injective g) (P : ι → ProbabilityMeasure X)
    (l : Filter ι) [NeBot l] (a : ℕ → ℝ)
    (h : ∀ n : ℕ, Tendsto (fun t => ∫ x, g x ^ n ∂(P t : Measure X)) l (nhds (a n))) :
    ∃ Q : ProbabilityMeasure X, Tendsto P l (nhds Q) ∧
      ∀ n : ℕ, (∫ x, g x ^ n ∂(Q : Measure X)) = a n := by
  classical
  have hC (U : Ultrafilter ι) : ∃ Q, Tendsto P (U : Filter ι) (nhds Q) := by
    obtain ⟨Q,_,hQ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map P) (by simp)
    exact ⟨Q,hQ⟩
  have hObs (U : Ultrafilter ι) (hU : (U : Filter ι) ≤ l) (Q : ProbabilityMeasure X)
      (hQ : Tendsto P (U : Filter ι) (nhds Q)) (n : ℕ) :
      (∫ x, g x ^ n ∂(Q : Measure X)) = a n := by
    let G : C(X,ℝ) := g^n
    have hG := (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp hQ
    exact tendsto_nhds_unique hG ((h n).mono_left hU)
  obtain ⟨Q,hQ⟩ := hC (Ultrafilter.of l)
  have hMom := hObs (Ultrafilter.of l) (Ultrafilter.of_le _) Q hQ
  refine ⟨Q,?_,hMom⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨M,hM⟩ := hC U
  have he := Kyprianou.Ch10.Grey.compact_probability_moments_unique g hg M Q
    (fun n => (hObs U hU M hM n).trans (hMom n).symm)
  simpa [he] using hM
