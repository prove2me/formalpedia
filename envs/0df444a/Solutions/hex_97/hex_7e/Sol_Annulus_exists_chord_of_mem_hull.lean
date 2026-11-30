-- Prove2me | solution 1 for Annulus.exists_chord_of_mem_hull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:35.201835+00:00
-- url     : https://prove2.me/submissions/b80a287e-a13e-42c0-82bd-2b25ecca84d2

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Theorems.hex_58.hex_00.Thm_Annulus_convex_chord

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {P Q : Plank} {c : Plane} (hcP : c ∈ chord P)
    (hcQ : c ∈ chord Q) (m : Plane) {y : Plane} (hy : y ∈ hull P Q) :
    ∃ z ∈ chord P ∪ chord Q, inner ℝ z m = inner ℝ y m := by
  by_contra hcon
  push_neg at hcon
  set k := inner ℝ y m
  set g : Plane → ℝ := fun z => inner ℝ z m - k
  have hg0 : ∀ z ∈ chord P ∪ chord Q, g z ≠ 0 := fun z hz h =>
    hcon z hz (by simp only [g] at h; linarith)
  -- same sign as at `c` along each chord
  have hsign : ∀ S : Set Plane, Convex ℝ S → c ∈ S → S ⊆ chord P ∪ chord Q →
      ∀ z ∈ S, 0 < g z * g c := by
    intro S hS hcS hSsub z hz
    by_contra hneg
    push_neg at hneg
    have hz0 := hg0 z (hSsub hz)
    have hc0 := hg0 c (hSsub hcS)
    have hlt : g z * g c < 0 := lt_of_le_of_ne hneg (mul_ne_zero hz0 hc0)
    set t := g c / (g c - g z)
    have hden : g c - g z ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hlt; nlinarith [sq_nonneg (g c)]
    have ht0 : 0 ≤ t := by
      rcases lt_or_gt_of_ne hc0 with h | h
      · have : g z > 0 := by
          by_contra h'; push_neg at h'; nlinarith
        exact div_nonneg_of_nonpos h.le (by linarith)
      · have : g z < 0 := by
          by_contra h'; push_neg at h'; nlinarith
        exact div_nonneg h.le (by linarith)
    have ht1 : t ≤ 1 := by
      rcases lt_or_gt_of_ne hc0 with h | h
      · have : g z > 0 := by
          by_contra h'; push_neg at h'; nlinarith
        rw [div_le_one_of_neg (by linarith)]; linarith
      · have : g z < 0 := by
          by_contra h'; push_neg at h'; nlinarith
        rw [div_le_one (by linarith)]; linarith
    have hmem : (1 - t) • c + t • z ∈ S := hS hcS hz (by linarith) ht0 (by ring)
    apply hg0 _ (hSsub hmem)
    simp only [g, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have : inner ℝ c m = g c + k := by simp only [g]; ring
    have h2 : inner ℝ z m = g z + k := by simp only [g]; ring
    rw [this, h2]
    simp only [t]
    field_simp
    ring
  have hall : ∀ z ∈ chord P ∪ chord Q, 0 < g z * g c := by
    rintro z (hz | hz)
    · exact hsign _ (convex_chord P) hcP subset_union_left z hz
    · exact hsign _ (convex_chord Q) hcQ subset_union_right z hz
  -- the open half-plane `{g · g c > 0}` is convex and contains both chords
  have hconv : Convex ℝ {z : Plane | 0 < g z * g c} := by
    intro x hx z hz a b ha hb hab
    simp only [mem_setOf_eq, g] at hx hz ⊢
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have : a * inner ℝ x m + b * inner ℝ z m - k =
        a * (inner ℝ x m - k) + b * (inner ℝ z m - k) := by
      linear_combination k * hab
    rw [this, add_mul, mul_assoc, mul_assoc]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hz.le)
    · subst ha'
      simp only [zero_add] at hab
      subst hab
      simpa using hz
  have hsub : hull P Q ⊆ {z : Plane | 0 < g z * g c} :=
    convexHull_min (fun z hz => hall z hz) hconv
  have := hsub hy
  simp only [mem_setOf_eq, g, k, sub_self, zero_mul] at this
  exact lt_irrefl 0 this
end Annulus
