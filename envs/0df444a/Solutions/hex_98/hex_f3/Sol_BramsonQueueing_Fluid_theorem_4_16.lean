-- Prove2me | solution 1 for BramsonQueueing.Fluid.theorem_4_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:43:48.369418+00:00
-- url     : https://prove2.me/submissions/19269b75-2a17-4c91-aeba-b9ab21eda19c

import Theorems.hex_93.hex_26.Thm_BramsonQueueing_Fluid_Aux_harris_invariant_of_drift
import Theorems.hex_ed.hex_d2.Thm_BramsonQueueing_Fluid_Aux_harris_recurrent_of_drift
import Theorems.hex_3c.hex_b3.Thm_BramsonQueueing_Fluid_Aux_moment_bound
import Theorems.hex_cb.hex_60.Thm_BramsonQueueing_Fluid_Aux_drift_of_fluid_limits_stable

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open BramsonQueueing.Fluid

namespace BQ3_Main

variable {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

lemma uoc_unique {f : ℕ → SixPath K J} {q q' : SixPath K J} (h : SixUOC f q)
    (r : ℕ → ℕ) (hr : StrictMono r) (h' : SixUOC (fun i => f (r i)) q') : q = q' := by
  have key : ∀ (g g' : ℝ → ℝ) , (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |g n - g' 0| < ε ∧ |g' n - g' 1| < ε) → True := fun _ _ _ => trivial
  clear key

  have hpt : ∀ (t : ℝ≥0) (a b : ℝ) (F : ℕ → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, |F n - a| < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, |F (r n) - b| < ε) → a = b := by
    intro t a b F h1 h2
    by_contra hne
    have hε : 0 < |a - b| / 2 := by
      have : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
      linarith
    obtain ⟨n₁, hn₁⟩ := h1 _ hε
    obtain ⟨n₂, hn₂⟩ := h2 _ hε
    have e1 := hn₁ (r (max n₁ n₂)) (le_trans (le_max_left _ _) (hr.id_le _))
    have e2 := hn₂ (max n₁ n₂) (le_max_right _ _)
    have : |a - b| ≤ |F (r (max n₁ n₂)) - a| + |F (r (max n₁ n₂)) - b| := by
      calc |a - b| = |(F (r (max n₁ n₂)) - b) - (F (r (max n₁ n₂)) - a)| := by ring_nf
        _ ≤ _ := by rw [add_comm]; exact abs_sub _ _
    linarith
  obtain ⟨A, D, T, W, Y, Z⟩ := q
  obtain ⟨A', D', T', W', Y', Z'⟩ := q'
  simp only [SixUOC] at h h'
  have comp : ∀ (t : ℝ≥0), (∀ k, A t k = A' t k ∧ D t k = D' t k ∧ T t k = T' t k ∧ Z t k = Z' t k)
      ∧ (∀ j, W t j = W' t j ∧ Y t j = Y' t j) := by
    intro t
    refine ⟨fun k => ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
    · refine hpt t _ _ (fun n => (f n).A t k) (fun ε hε => ?_) (fun ε hε => ?_)
      · obtain ⟨n₀, hn⟩ := h t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).1⟩
      · obtain ⟨n₀, hn⟩ := h' t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).1⟩
    · refine hpt t _ _ (fun n => (f n).D t k) (fun ε hε => ?_) (fun ε hε => ?_)
      · obtain ⟨n₀, hn⟩ := h t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).2.1⟩
      · obtain ⟨n₀, hn⟩ := h' t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).2.1⟩
    · refine hpt t _ _ (fun n => (f n).T t k) (fun ε hε => ?_) (fun ε hε => ?_)
      · obtain ⟨n₀, hn⟩ := h t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).2.2.1⟩
      · obtain ⟨n₀, hn⟩ := h' t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).2.2.1⟩
    · refine hpt t _ _ (fun n => (f n).Z t k) (fun ε hε => ?_) (fun ε hε => ?_)
      · obtain ⟨n₀, hn⟩ := h t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).2.2.2⟩
      · obtain ⟨n₀, hn⟩ := h' t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).1 k).2.2.2⟩
    · refine hpt t _ _ (fun n => (f n).W t j) (fun ε hε => ?_) (fun ε hε => ?_)
      · obtain ⟨n₀, hn⟩ := h t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).2 j).1⟩
      · obtain ⟨n₀, hn⟩ := h' t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).2 j).1⟩
    · refine hpt t _ _ (fun n => (f n).Y t j) (fun ε hε => ?_) (fun ε hε => ?_)
      · obtain ⟨n₀, hn⟩ := h t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).2 j).2⟩
      · obtain ⟨n₀, hn⟩ := h' t ε hε; exact ⟨n₀, fun n hn' => ((hn n hn' t le_rfl).2 j).2⟩
  congr 1 <;> funext t i
  · exact ((comp t).1 i).1
  · exact ((comp t).1 i).2.1
  · exact ((comp t).1 i).2.2.1
  · exact ((comp t).2 i).1
  · exact ((comp t).2 i).2
  · exact ((comp t).1 i).2.2.2

lemma fluid_stable_of_model (n : HLNetwork d S Ω) (model : FluidModel d)
    (hA : Associated n model) (hS : model.Stable) : FluidLimitsStable n := by
  obtain ⟨N, hN, hNq⟩ := hS
  refine ⟨N, hN, fun q hq => ?_⟩
  obtain ⟨ω, hω, a, x, hadm, huoc⟩ := hq
  obtain ⟨r, hr, q', hq', hsol⟩ := hA ω hω a x hadm
  have : q = q' := uoc_unique huoc r hr hq'
  subst this
  exact hNq q hsol

theorem main (n : HLNetwork d S Ω)
    (hpetite : ∀ κ : ℝ≥0, 0 < κ → Petite n.process {x | n.size x ≤ κ})
    (h : FluidLimitsStable n) : PositiveHarris n.process := by
  have hp : ∀ κ : ℝ, 0 < κ → Petite n.process {x | ((n.size x : ℝ≥0) : ℝ) ≤ κ} := by
    intro κ hκ
    have : {x | ((n.size x : ℝ≥0) : ℝ) ≤ κ} = {x | n.size x ≤ κ.toNNReal} := by
      ext x; simp only [Set.mem_setOf_eq]
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hκ.le]
    rw [this]; exact hpetite _ (Real.toNNReal_pos.mpr hκ)
  have hV0 : ∀ x, 0 ≤ ((n.size x : ℝ≥0) : ℝ) := fun x => NNReal.coe_nonneg _
  have hdrift := Aux.drift_of_fluid_limits_stable n h
  have hmom := Aux.moment_bound n
  exact ⟨Aux.harris_recurrent_of_drift n.process n.μ n.common_law _ hV0 hp hdrift,
    Aux.harris_invariant_of_drift n.process n.μ n.common_law _ hV0 hp hmom hdrift⟩

end BQ3_Main

theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)
    (hpetite : ∀ κ : ℝ≥0, 0 < κ → Petite n.process {x | n.size x ≤ κ}) :
    (FluidLimitsStable n → PositiveHarris n.process) ∧
    (∀ model : FluidModel d, Associated n model → model.Stable → PositiveHarris n.process) :=
  ⟨fun h => BQ3_Main.main n hpetite h,
   fun model hA hS => BQ3_Main.main n hpetite (BQ3_Main.fluid_stable_of_model n model hA hS)⟩
