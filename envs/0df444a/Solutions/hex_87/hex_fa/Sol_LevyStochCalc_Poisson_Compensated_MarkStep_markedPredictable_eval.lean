-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.MarkStep.markedPredictable_eval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:30:44.646402+00:00
-- url     : https://prove2.me/submissions/2dec3a69-5238-4594-9ed1-6b58c928d24c

import Definitions.hex_ca.hex_b7.Def_LevyStochCalc_Poisson_MarkStepPathwise_F001
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace LevyStochCalc.Poisson.Compensated
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν] {P : Measure Ω} [IsProbabilityMeasure P] {g : TimeGrid}
namespace MarkStep
theorem _root_.solution (G : MarkStep Ω E ν g)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hG : G.Adapted ℱ) :
    Probability.MarkedPredictable ℱ ν fun ω s e => G.eval s e ω := by
  classical
  have hterm : ∀ i, i < g.N₀ → ∀ k : Fin G.K,
      Measurable[Probability.markedPredictableSigma ℱ ν] fun p : Ω × ℝ × E =>
        (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k).indicator
          (fun _ : ℝ × E => G.ξ i k p.1) p.2 := by
    intro i hi k U hU
    have hξU : MeasurableSet[ℱ (g.p i)] (G.ξ i k ⁻¹' U) := (hG i hi k).measurable hU
    have hbig : MeasurableSet[Probability.markedPredictableSigma ℱ ν]
        ((G.ξ i k ⁻¹' U) ×ˢ (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k)) :=
      MeasurableSpace.measurableSet_generateFrom
        ⟨g.p i, g.p (i + 1), _, _, g.p_nonneg hi.le, hξU, G.B_measurable k, G.B_finite k, rfl⟩
    have huniv : MeasurableSet[Probability.markedPredictableSigma ℱ ν]
        ((Set.univ : Set Ω) ×ˢ (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k)) :=
      MeasurableSpace.measurableSet_generateFrom
        ⟨g.p i, g.p (i + 1), _, _, g.p_nonneg hi.le, MeasurableSet.univ, G.B_measurable k,
          G.B_finite k, rfl⟩
    by_cases h0 : (0 : ℝ) ∈ U
    · have hset : (fun p : Ω × ℝ × E => (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k).indicator
          (fun _ : ℝ × E => G.ξ i k p.1) p.2) ⁻¹' U
          = ((G.ξ i k ⁻¹' U) ×ˢ (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k))
            ∪ ((Set.univ : Set Ω) ×ˢ (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k))ᶜ := by
        ext p
        by_cases hp : p.2 ∈ Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k
        · have hL := Set.indicator_of_mem hp fun _ : ℝ × E => G.ξ i k p.1
          constructor
          · intro h
            rw [Set.mem_preimage, hL] at h
            exact Or.inl (Set.mem_prod.mpr ⟨h, hp⟩)
          · intro h
            rw [Set.mem_preimage, hL]
            rcases h with h | h
            · exact (Set.mem_prod.mp h).1
            · exact absurd (Set.mem_prod.mpr ⟨Set.mem_univ p.1, hp⟩) h
        · have hL := Set.indicator_of_notMem hp fun _ : ℝ × E => G.ξ i k p.1
          constructor
          · intro _
            exact Or.inr fun h => hp (Set.mem_prod.mp h).2
          · intro _
            rw [Set.mem_preimage, hL]
            exact h0
      rw [hset]
      exact hbig.union huniv.compl
    · have hset : (fun p : Ω × ℝ × E => (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k).indicator
          (fun _ : ℝ × E => G.ξ i k p.1) p.2) ⁻¹' U
          = (G.ξ i k ⁻¹' U) ×ˢ (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k) := by
        ext p
        by_cases hp : p.2 ∈ Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k
        · have hL := Set.indicator_of_mem hp fun _ : ℝ × E => G.ξ i k p.1
          constructor
          · intro h
            rw [Set.mem_preimage, hL] at h
            exact Set.mem_prod.mpr ⟨h, hp⟩
          · intro h
            rw [Set.mem_preimage, hL]
            exact (Set.mem_prod.mp h).1
        · have hL := Set.indicator_of_notMem hp fun _ : ℝ × E => G.ξ i k p.1
          constructor
          · intro h
            rw [Set.mem_preimage, hL] at h
            exact absurd h h0
          · intro h
            exact absurd (Set.mem_prod.mp h).2 hp
      rw [hset]
      exact hbig
  have hrw : (fun p : Ω × ℝ × E => G.eval p.2.1 p.2.2 p.1)
      = fun p : Ω × ℝ × E => ∑ i ∈ Finset.range g.N₀, ∑ k : Fin G.K,
        (Set.Ioc (g.p i) (g.p (i + 1)) ×ˢ G.B k).indicator
          (fun _ : ℝ × E => G.ξ i k p.1) p.2 :=
    funext fun p => G.eval_eq_sum_indicator p.2 p.1
  change Measurable[Probability.markedPredictableSigma ℱ ν] _
  rw [hrw]
  exact Finset.measurable_sum _ fun i hi =>
    Finset.measurable_sum _ fun k _ => hterm i (Finset.mem_range.mp hi) k
section RestrictMarks
variable {A : Set E}
end RestrictMarks
end MarkStep
end LevyStochCalc.Poisson.Compensated
