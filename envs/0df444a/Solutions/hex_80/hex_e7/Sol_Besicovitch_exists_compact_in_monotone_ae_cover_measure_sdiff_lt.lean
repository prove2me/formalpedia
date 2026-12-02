-- Prove2me | solution 1 for Besicovitch.exists_compact_in_monotone_ae_cover_measure_sdiff_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:12.729912+00:00
-- url     : https://prove2.me/submissions/73fd9956-1399-493f-a52b-3db5e5cc26d6

module
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open Besicovitch
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [T2Space X]
namespace Besicovitch
theorem _root_.solution {mu : Measure X}
    [Measure.InnerRegularCompactLTTop mu] {A : Set X} (hA : MeasurableSet A)
    (hA_finite : mu A ≠ ∞) {G : ℕ → Set X} (hG_measurable : ∀ n, MeasurableSet (G n))
    (hG_subset : ∀ n, G n ⊆ A) (hG_mono : Monotone G)
    (hcovered : ∀ᵐ x ∂mu.restrict A, x ∈ ⋃ n, G n)
    {epsilon : ℝ≥0∞} (hepsilon : 0 < epsilon) :
    ∃ (n : ℕ) (F : Set X), IsCompact F ∧ F ⊆ G n ∧ mu (A \ F) < epsilon := by
  have hnull : mu (⋂ n, A \ G n) = 0 := by
    have hnull_restrict : (mu.restrict A) (⋂ n, A \ G n) = 0 := by
      rw [← ae_eq_empty]
      refine eventuallyEq_set.2 ?_
      filter_upwards [hcovered] with x hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      constructor
      · intro hx_inter
        have hxn : x ∈ A \ G n := mem_iInter.1 hx_inter n
        exact (hxn.2 hn).elim
      · simp
    rw [Measure.restrict_apply' hA] at hnull_restrict
    have hinter_subset : (⋂ n, A \ G n) ⊆ A := by
      intro x hx
      have hx0 : x ∈ A \ G 0 := mem_iInter.1 hx 0
      exact hx0.1
    simpa only [inter_eq_self_of_subset_left hinter_subset] using hnull_restrict
  have hanti : Antitone fun n ↦ A \ G n := by
    intro m n hmn x hx
    exact ⟨hx.1, fun hxG ↦ hx.2 (hG_mono hmn hxG)⟩
  have hmeasurable (n : ℕ) : NullMeasurableSet (A \ G n) mu :=
    (hA.diff (hG_measurable n)).nullMeasurableSet
  have hfinite : ∃ n : ℕ, mu (A \ G n) ≠ ∞ :=
    ⟨0, ne_top_of_le_ne_top hA_finite (measure_mono sdiff_subset)⟩
  have hinf : (⨅ n, mu (A \ G n)) = 0 := by
    rw [← hanti.measure_iInter hmeasurable hfinite, hnull]
  have hexceptional (epsilon : ℝ≥0∞) (hepsilon : 0 < epsilon) :
      ∃ n, mu (A \ G n) < epsilon := by
    by_contra h
    push Not at h
    have : epsilon ≤ (⨅ n, mu (A \ G n)) := le_iInf h
    rw [hinf] at this
    exact (not_le_of_gt hepsilon) this
  have hhalf : 0 < epsilon / 2 := ENNReal.div_pos hepsilon.ne' (by norm_num)
  obtain ⟨m, hm⟩ := hexceptional (epsilon / 2) hhalf
  have hG_finite : mu (G m) ≠ ∞ :=
    ne_top_of_le_ne_top hA_finite (measure_mono (hG_subset m))
  obtain ⟨F, hFG, hF_compact, hGF⟩ :=
    (hG_measurable m).exists_isCompact_sdiff_lt hG_finite hhalf.ne'
  refine ⟨m, F, hF_compact, hFG, ?_⟩
  have hsubset : A \ F ⊆ (A \ G m) ∪ (G m \ F) := by
    intro x hx
    by_cases hxG : x ∈ G m
    · exact Or.inr ⟨hxG, hx.2⟩
    · exact Or.inl ⟨hx.1, hxG⟩
  calc
    mu (A \ F) ≤ mu ((A \ G m) ∪ (G m \ F)) := measure_mono hsubset
    _ ≤ mu (A \ G m) + mu (G m \ F) := measure_union_le _ _
    _ < epsilon / 2 + epsilon / 2 := ENNReal.add_lt_add hm hGF
    _ = epsilon := ENNReal.add_halves epsilon
end Besicovitch
