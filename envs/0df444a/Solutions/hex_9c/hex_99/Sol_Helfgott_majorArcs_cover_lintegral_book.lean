-- Prove2me | solution 1 for Helfgott.majorArcs_cover_lintegral_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T03:54:31.821019+00:00
-- url     : https://prove2.me/submissions/5b9b5ab1-eeb7-47ec-80d1-9fe5bee05c6d

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
open MeasureTheory Set Finset
open scoped BigOperators ENNReal Topology
open Helfgott


open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace Helfgott

theorem inner_arcs_le (g : AddCircle (1 : ℝ) → ℝ≥0∞) {δ₀ : ℝ} {K : ℕ} {x : ℝ} (q : ℕ) :
    ∫⁻ α in (⋃ b ∈ Bset q, arc δ₀ (K : ℝ) x q b), g α ∂(AddCircle.haarAddCircle) ≤
      ∑ b ∈ Bset q, ∫⁻ α in arc δ₀ (K : ℝ) x q b, g α ∂(AddCircle.haarAddCircle) := by
  classical
  have hU : (⋃ b ∈ Bset q, arc δ₀ (K : ℝ) x q b)
      = ⋃ b : ↥(Bset q), arc δ₀ (K : ℝ) x q (b : ℕ) :=
    (Set.iUnion_subtype (fun b : ℕ => b ∈ Bset q) (fun b : ↥(Bset q) => arc δ₀ (K : ℝ) x q (b : ℕ))).symm
  calc ∫⁻ α in (⋃ b ∈ Bset q, arc δ₀ (K : ℝ) x q b), g α ∂(AddCircle.haarAddCircle)
      = ∫⁻ α in (⋃ b : ↥(Bset q), arc δ₀ (K : ℝ) x q (b : ℕ)), g α ∂(AddCircle.haarAddCircle) := by
          rw [hU]
    _ ≤ ∫⁻ α, g α ∂(Measure.sum fun b : ↥(Bset q) =>
          (AddCircle.haarAddCircle).restrict (arc δ₀ (K : ℝ) x q (b : ℕ))) :=
        lintegral_mono' Measure.restrict_iUnion_le (le_refl g)
    _ = ∑' b : ↥(Bset q), ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (arc δ₀ (K : ℝ) x q (b : ℕ))) :=
        lintegral_sum_measure g _
    _ = ∑ b ∈ Bset q, ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (arc δ₀ (K : ℝ) x q b)) := by
        rw [tsum_eq_sum (s := (Bset q).attach) (fun b hb => by simp at hb)]
        exact Finset.sum_attach (Bset q) (fun b : ℕ =>
          ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (arc δ₀ (K : ℝ) x q (b : ℕ))))
    _ = ∑ b ∈ Bset q, ∫⁻ α in arc δ₀ (K : ℝ) x q b, g α ∂(AddCircle.haarAddCircle) := rfl

end Helfgott

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace Helfgott

theorem cover_incl {δ₀ : ℝ} {K : ℕ} {x : ℝ} :
    majorArcs δ₀ K x ⊆ ⋃ q ∈ Qset (K : ℝ), ⋃ b ∈ Bset q, arc δ₀ (K : ℝ) x q b := by
  classical
  rintro α ⟨q, a, hq0, haq, hcop, hbr⟩
  have hqt : (qt q : ℝ) ≤ 2 * (K : ℝ) := by
    rcases hbr with ⟨ho, hqR, _⟩ | ⟨he, hqR, _⟩
    · unfold qt
      rw [if_neg (Nat.not_even_iff_odd.2 ho)]
      have h1 : (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast hqR
      push_cast
      linarith
    · unfold qt
      rw [if_pos he]
      exact_mod_cast hqR
  have hqcast : (q : ℝ) ≤ 2 * (K : ℝ) := by
    have h2 : (q : ℝ) ≤ (qt q : ℝ) := by
      unfold qt; split <;> push_cast <;> linarith
    linarith
  have hfloor : q ≤ ⌊2 * (K : ℝ)⌋₊ :=
    (Nat.le_floor_iff (by positivity)).2 hqcast
  have hqmem : q ∈ Qset (K : ℝ) :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hq0, hfloor⟩, hqt⟩
  have hbmem : a ∈ Bset q := Finset.mem_filter.2 ⟨Finset.mem_range.2 haq, hcop⟩
  refine Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨hqmem, Set.mem_iUnion.2 ⟨a, ?_⟩⟩⟩
  refine Set.mem_iUnion.2 ⟨hbmem, ?_⟩
  rcases hbr with ⟨ho, _, hd⟩ | ⟨he, _, hd⟩
  · have hqeq : qt q = 2 * q := by unfold qt; rw [if_neg (Nat.not_even_iff_odd.2 ho)]
    simp only [arc, wrad, hqeq, Set.mem_setOf_eq]
    push_cast
    convert hd using 3 <;> push_cast <;> ring
  · have hqeq : qt q = q := by unfold qt; rw [if_pos he]
    simp only [arc, wrad, hqeq, Set.mem_setOf_eq]
    convert hd using 3 <;> push_cast <;> ring

end Helfgott

namespace Helfgott

theorem cover_lin_outer_aux (g : AddCircle (1 : ℝ) → ℝ≥0∞) {δ₀ : ℝ} {K : ℕ} {x : ℝ} :
    ∫⁻ α in majorArcs δ₀ K x, g α ∂(AddCircle.haarAddCircle) ≤
      ∑ q ∈ Qset (K : ℝ), ∑ b ∈ Bset q,
        ∫⁻ α in arc δ₀ (K : ℝ) x q b, g α ∂(AddCircle.haarAddCircle) := by
  classical
  have hsub : majorArcs δ₀ K x ⊆ ⋃ q ∈ Qset (K : ℝ), ⋃ b ∈ Bset q, arc δ₀ (K : ℝ) x q b :=
    cover_incl
  set t : ↥(Qset (K : ℝ)) → Set (AddCircle (1 : ℝ)) :=
    fun q => ⋃ b ∈ Bset (q : ℕ), arc δ₀ (K : ℝ) x (q : ℕ) b with ht
  have hU : (⋃ q ∈ Qset (K : ℝ), ⋃ b ∈ Bset q, arc δ₀ (K : ℝ) x q b)
      = ⋃ q : ↥(Qset (K : ℝ)), t q := by
    rw [ht]
    exact (Set.iUnion_subtype (fun q : ℕ => q ∈ Qset (K : ℝ))
      (fun q : ↥(Qset (K : ℝ)) => ⋃ b ∈ Bset (q : ℕ), arc δ₀ (K : ℝ) x (q : ℕ) b)).symm
  calc ∫⁻ α in majorArcs δ₀ K x, g α ∂(AddCircle.haarAddCircle)
      = ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (majorArcs δ₀ K x)) := rfl
    _ ≤ ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict
          (⋃ q ∈ Qset (K : ℝ), ⋃ b ∈ Bset q, arc δ₀ (K : ℝ) x q b)) :=
        lintegral_mono' (Measure.restrict_mono hsub le_rfl) (le_refl g)
    _ = ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (⋃ q : ↥(Qset (K : ℝ)), t q)) := by
        rw [hU]
    _ ≤ ∫⁻ α, g α ∂(Measure.sum fun q : ↥(Qset (K : ℝ)) =>
          (AddCircle.haarAddCircle).restrict (t q)) :=
        lintegral_mono' Measure.restrict_iUnion_le (le_refl g)
    _ = ∑' q : ↥(Qset (K : ℝ)), ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (t q)) :=
        lintegral_sum_measure g _
    _ ≤ ∑' q : ↥(Qset (K : ℝ)), ∑ b ∈ Bset (q : ℕ),
          ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (arc δ₀ (K : ℝ) x (q : ℕ) b)) := by
        refine ENNReal.tsum_le_tsum (fun q => ?_)
        simpa [ht] using inner_arcs_le (g := g) (K := K) (x := x) (q := (q : ℕ))
    _ = ∑ q ∈ Qset (K : ℝ), ∑ b ∈ Bset q,
          ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (arc δ₀ (K : ℝ) x q b)) := by
        rw [tsum_eq_sum (s := (Qset (K : ℝ)).attach) (fun q hq => by simp at hq)]
        rw [Finset.sum_attach (Qset (K : ℝ)) (fun q : ℕ =>
          ∑ b ∈ Bset q, ∫⁻ α, g α ∂((AddCircle.haarAddCircle).restrict (arc δ₀ (K : ℝ) x q b)))]
    _ = ∑ q ∈ Qset (K : ℝ), ∑ b ∈ Bset q,
          ∫⁻ α in arc δ₀ (K : ℝ) x q b, g α ∂(AddCircle.haarAddCircle) := rfl

end Helfgott

namespace Helfgott
end Helfgott

theorem solution (g : AddCircle (1 : ℝ) → ℝ≥0∞) {δ₀ : ℝ} {K : ℕ} {x : ℝ} :
    ∫⁻ α in majorArcs δ₀ K x, g α ∂(AddCircle.haarAddCircle) ≤
      ∑ q ∈ Qset (K : ℝ), ∑ b ∈ Bset q,
        ∫⁻ α in arc δ₀ (K : ℝ) x q b, g α ∂(AddCircle.haarAddCircle) :=
  Helfgott.cover_lin_outer_aux g
