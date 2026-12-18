-- Prove2me | solution 1 for ScreeningFrontiers.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:34.314052+00:00
-- url     : https://prove2.me/submissions/74404190-272a-449d-a1b5-a59edb941220

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Theorems.hex_0b.hex_7d.Thm_ScreeningFrontiers_core_det
import Theorems.hex_09.hex_df.Thm_ScreeningFrontiers_thm4_necessity

open MeasureTheory Set ScreeningFrontiers

lemma sf1_vmono {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ)
    (hM : IsScreeningModel tl th o v vt) : ∀ x, MonotoneOn (v x) (Icc tl th) := by
  intro x
  by_cases hx : x = o
  · subst hx; intro a _ b _ _; simp [hM.2.2.1]
  · exact (hM.2.2.2.2.2.2 x hx).monotoneOn

lemma sf3_GF_core {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (x0 : X) (v : X → ℝ → ℝ) (tl th : ℝ) (htl : tl ≤ th) (Xs : Set X) (r : X → X → Prop)
    (A : Set (ProbabilityMeasure X)) (hGF : IsGeneralizedFrontierWith v tl th Xs r A) :
    Xs.Nonempty ∧ (∀ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A, IsLotteryOn Xs a) ∧
    (∀ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A,
      ∀ b ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A, stLE r Xs a b ∨ stLE r Xs b a) ∧
    (∀ x : X, ∀ t ∈ Icc tl th, ∃ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A,
      lotteryValue v a t = v x t ∧ ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s) := by
  obtain ⟨hcpt, htot, hAc, hAY, hAtot, hcov, hsid⟩ := hGF
  have hcov' : ∀ x : X, ∀ t ∈ Icc tl th, ∃ a ∈ (fun a : ProbabilityMeasure X => (a : Measure X)) '' A,
      lotteryValue v a t = v x t ∧ ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s := by
    intro x t ht
    obtain ⟨a, ha, hsc⟩ := hcov x t ht
    exact ⟨a, ⟨a, ha, rfl⟩, le_antisymm ((hsc t ht).1 le_rfl) ((hsc t ht).2 le_rfl),
      fun s hs hts => (hsc s hs).1 hts⟩
  refine ⟨?_, ?_, ?_, hcov'⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨a, ⟨a', ha', rfl⟩, -⟩ := hcov' x0 tl ⟨le_rfl, htl⟩
    have h0 := hAY a' ha'
    rw [hne, Set.compl_empty] at h0
    simp at h0
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨inferInstance, hAY a ha⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hAtot a ha b hb

theorem solution {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (hv : ∀ x, ∀ t ∈ Icc tl th, 0 ≤ v x t)
    (Y : Set X) (hYfin : Y.Finite) (hoY : o ∈ Y) (hOIE : HasOIE v vt tl th Y) :
    (∀ μ : Measure ℝ, IsTypeDistribution (Icc tl th) μ →
        OptimalMenu v (Icc tl th) univ μ (fun _ => 0) Y) ↔
      IsGeneralizedFrontier v tl th Y := by
  constructor
  · exact thm4_necessity tl th o v vt hM hv Y hYfin hoY hOIE
  · rintro ⟨r, A, hGF⟩ μ hμ
    have hGF' := hGF
    obtain ⟨hcpt, htot, hAc, hAY, hAtot, hcov, hsid⟩ := hGF'
    obtain ⟨hne, hlotA, htotA, hcovA⟩ := sf3_GF_core o v tl th hM.1.le Y r A hGF
    have hlam : IsRedistributive (Icc tl th) μ (fun _ => (0 : ℝ)) :=
      ⟨continuousOn_const, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, by simp⟩
    exact core_det tl th hM.1 v hM.2.2.2.1 (sf1_vmono tl th o v vt hM) Y hcpt
      hne r htot hsid _ hlotA htotA (Icc tl th) subset_rfl
      (fun t ht ε hε => ⟨t, ht, by simpa using hε⟩) hcovA μ hμ (by simp) _ hlam
