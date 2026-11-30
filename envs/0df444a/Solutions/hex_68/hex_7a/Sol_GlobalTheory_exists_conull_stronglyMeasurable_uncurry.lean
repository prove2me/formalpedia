-- Prove2me | solution 1 for GlobalTheory.exists_conull_stronglyMeasurable_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:06:28.91829+00:00
-- url     : https://prove2.me/submissions/09a29811-106e-4225-817b-7dabee85d537

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology
namespace GlobalTheory
theorem _root_.solution {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F : ℝ → α → ℂ) (hc : ∀ x, Continuous fun r => F r x)
    (hm : ∀ s, AEStronglyMeasurable (F s) μ) :
    ∃ N : Set α, (∀ᵐ x ∂μ, x ∈ N) ∧
      StronglyMeasurable (Function.uncurry fun s x => N.indicator (F s) x) := by
  have h1 : ∀ᵐ x ∂μ, ∀ q : ℚ, F q x = (hm q).mk (F q) x :=
    ae_all_iff.2 fun q => (hm q).ae_eq_mk
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  refine ⟨Mᶜ, ?_, ?_⟩
  · exact compl_mem_ae_iff.2 hM0
  have hcont : ∀ x, Continuous fun s => Mᶜ.indicator (F s) x := by
    intro x
    by_cases hx : x ∈ Mᶜ
    · simpa only [indicator_of_mem hx] using hc x
    · simpa only [indicator_of_notMem hx] using continuous_const
  have hq : ∀ q : ℚ, StronglyMeasurable (Mᶜ.indicator (F q)) := by
    intro q
    have : Mᶜ.indicator (F q) = Mᶜ.indicator ((hm q).mk (F q)) := by
      funext x
      by_cases hx : x ∈ Mᶜ
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        by_contra hne
        exact hx (hM fun hall => hne (hall q))
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rw [this]
    exact (hm q).stronglyMeasurable_mk.indicator hMm.compl
  refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont ?_
  intro s
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
    ((Rat.denseRange_cast (𝕜 := ℝ)) s)
  choose q hq' using hu
  refine stronglyMeasurable_of_tendsto (u := atTop) (f := fun n => Mᶜ.indicator (F (q n)))
    (fun n => hq _) ?_
  rw [tendsto_pi_nhds]
  intro x
  have := ((hcont x).tendsto s).comp hlim
  refine this.congr fun n => ?_
  simp only [Function.comp, hq']
end GlobalTheory
