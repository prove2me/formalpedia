-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.Renewal.good_primitives_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:48:06.307112+00:00
-- url     : https://prove2.me/submissions/3c2c80a1-0ddb-45cf-bd90-ff88667dcaa6

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
open BramsonQueueing.FIFOKelly

namespace BQ4_PB

theorem slln_of {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (hint : Integrable (X 0) μ) (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  strong_law_ae_real X hint (fun i j hij => hind i j hij) hid

end BQ4_PB

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) :
    ∀ᵐ ω ∂N.process.probability, GoodPrimitives N.parameters N.primitives ω := by
  obtain ⟨hprob, hmeas, hind, hid, h0, h1, h2, hP⟩ := N.primitive_laws
  set μ := N.process.probability
  set U := N.primitives
  have hpair : ∀ a k (i j : ℕ), i ≠ j → IndepFun (U.draw a k i) (U.draw a k j) μ := by
    intro a k i j hij
    exact hind.indepFun (i := (a, k, i)) (j := (a, k, j)) (by simp [hij])

  have hpos0 : ∀ᵐ ω ∂μ, ∀ k n, 0 < N.parameters.data.lam k → 0 < U.draw 0 k n ω := by
    rw [ae_all_iff]; intro k
    by_cases hk : 0 < N.parameters.data.lam k
    · rw [ae_all_iff]; intro n
      have := (hid 0 k n).symm.ae_mem_snd (t := Ioi (0:ℝ)) measurableSet_Ioi
        (by filter_upwards [(h0 k hk).1] with ω hω using hω)
      filter_upwards [this] with ω hω _ using hω
    · exact Eventually.of_forall (fun ω n h => absurd h hk)
  have hpos1 : ∀ᵐ ω ∂μ, ∀ k n, 0 < U.draw 1 k n ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro n
    have := (hid 1 k n).symm.ae_mem_snd (t := Ioi (0:ℝ)) measurableSet_Ioi
      (by filter_upwards [(h1 k).1] with ω hω using hω)
    filter_upwards [this] with ω hω using hω
  have hcode : ∀ᵐ ω ∂μ, ∀ k n, U.draw 2 k n ω = 0 ∨ ∃ l : Fin K,
      U.draw 2 k n ω = ((l.val + 1 : ℕ) : ℝ) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro n
    set T : Set ℝ := {0} ∪ ⋃ l : Fin K, {((l.val + 1 : ℕ) : ℝ)} with hT
    have hTm : MeasurableSet T :=
      (measurableSet_singleton _).union (MeasurableSet.iUnion fun _ => measurableSet_singleton _)
    have hmem : ∀ y : ℝ, y ∈ T ↔ (y = 0 ∨ ∃ l : Fin K, y = ((l.val + 1 : ℕ) : ℝ)) := by
      intro y; simp only [hT, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
    have := (hid 2 k n).symm.ae_mem_snd (t := T) hTm
      (by filter_upwards [h2 k] with ω hω using (hmem _).2 hω)
    filter_upwards [this] with ω hω using (hmem _).1 hω
  have hslln0 : ∀ᵐ ω ∂μ, ∀ k, 0 < N.parameters.data.lam k → Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, U.draw 0 k i ω) / n) atTop
      (𝓝 (N.parameters.data.lam k)⁻¹) := by
    rw [ae_all_iff]; intro k
    by_cases hk : 0 < N.parameters.data.lam k
    · have := BQ4_PB.slln_of μ (fun n => U.draw 0 k n) (h0 k hk).2.1 (hpair 0 k)
        (fun i => hid 0 k i)
      rw [(h0 k hk).2.2] at this
      filter_upwards [this] with ω hω _ using hω
    · exact Eventually.of_forall (fun ω h => absurd h hk)
  have hslln1 : ∀ᵐ ω ∂μ, ∀ k, Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, U.draw 1 k i ω) / n) atTop
      (𝓝 (N.parameters.data.m k)) := by
    rw [ae_all_iff]; intro k
    have := BQ4_PB.slln_of μ (fun n => U.draw 1 k n) (h1 k).2.1 (hpair 1 k)
      (fun i => hid 1 k i)
    rw [(h1 k).2.2] at this
    exact this
  have hrout : ∀ᵐ ω ∂μ, ∀ k l, Tendsto (fun n : ℕ => (routingCount U ω k l n : ℝ) / n)
      atTop (𝓝 (N.parameters.data.P k l)) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro l
    set c : ℝ := ((l.val + 1 : ℕ) : ℝ)
    have hg : Measurable (Set.indicator ({c} : Set ℝ) (fun _ => (1:ℝ))) :=
      measurable_const.indicator (measurableSet_singleton c)
    let Y : ℕ → Ω → ℝ := fun n => Set.indicator ({c} : Set ℝ) (fun _ => (1:ℝ)) ∘ U.draw 2 k n
    have hYint : Integrable (Y 0) μ := by
      refine Integrable.of_bound (C := 1) ((hg.comp (hmeas 2 k 0)).aestronglyMeasurable) ?_
      refine Eventually.of_forall (fun ω => ?_)
      simp only [Y, Function.comp, Set.indicator]
      split_ifs <;> norm_num
    have hYind : ∀ i j, i ≠ j → IndepFun (Y i) (Y j) μ := fun i j hij =>
      (hpair 2 k i j hij).comp hg hg
    have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (hid 2 k i).comp hg
    have hE : ∫ ω, Y 0 ω ∂μ = N.parameters.data.P k l := by
      have hset : MeasurableSet {ω | U.draw 2 k 0 ω = c} :=
        (hmeas 2 k 0) (measurableSet_singleton c)
      have : Y 0 = Set.indicator {ω | U.draw 2 k 0 ω = c} (1 : Ω → ℝ) := by
        funext ω; simp only [Y, Function.comp, Set.indicator, Set.mem_singleton_iff, Set.mem_ofPred_eq, Pi.one_apply]
      rw [this, integral_indicator_one hset, measureReal_def, hP k l,
        ENNReal.toReal_ofReal (N.parameters.data.P_nonneg k l)]
    have := BQ4_PB.slln_of μ Y hYint hYind hYid
    rw [hE] at this
    filter_upwards [this] with ω hω
    convert hω using 2 with n
    simp only [routingCount, Finset.natCast_card_filter, Y, Function.comp, Set.indicator,
      Set.mem_singleton_iff]
    rfl
  filter_upwards [hpos0, hpos1, hcode, hslln0, hslln1, hrout] with ω a b c d e f
  exact ⟨fun k n hk => a k n hk, b, c, d, e, f⟩
