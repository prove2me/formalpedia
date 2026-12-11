-- Prove2me | solution 1 for QSpeedupDepth.proposition_9_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:59:58.823348+00:00
-- url     : https://prove2.me/submissions/de9a3936-ff10-4131-b0bf-97734cd3bfe3

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions

set_option autoImplicit false

namespace QSpeedupDepth

open Finset
open Classical in
/-- The finset of cubes consistent with `π` (the filter appearing in `Wpi`). -/
noncomputable def consSet {N : ℕ} (π : Restr N) : Finset (Cube N) :=
  Finset.univ.filter (fun x => π.Consistent x)

lemma mem_consSet {N : ℕ} {π : Restr N} {x : Cube N} :
    x ∈ consSet π ↔ π.Consistent x := by
  simp [consSet]

lemma consistent_iff {N : ℕ} {π : Restr N} {x : Cube N} :
    π.Consistent x ↔ ∀ i, (π i).getD (x i) = x i := by
  unfold Restr.Consistent Restr.apply
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- Consistency with `π.extend k b` is consistency with `π` plus `x k = b`. -/
lemma consistent_extend {N : ℕ} {π : Restr N} {k : Fin N} {b : Bool} {x : Cube N}
    (hk : π k = none) :
    (π.extend k b).Consistent x ↔ π.Consistent x ∧ x k = b := by
  rw [consistent_iff, consistent_iff]
  constructor
  · intro h
    constructor
    · intro i
      by_cases hik : i = k
      · subst hik
        rw [hk]
        simp
      · have := h i
        simp [Restr.extend, Function.update, hik] at this
        exact this
    · have hk := h k
      simp [Restr.extend] at hk
      exact hk.symm
  · rintro ⟨hπ, hxk⟩ i
    by_cases hik : i = k
    · subst hik
      simp [Restr.extend, hxk]
    · have := hπ i
      simp [Restr.extend, Function.update, hik] at this ⊢
      exact this

lemma consSet_extend {N : ℕ} {π : Restr N} {k : Fin N} {b : Bool} (hk : π k = none) :
    consSet (π.extend k b) = (consSet π).filter (fun x => x k = b) := by
  ext x
  simp [mem_consSet, consistent_extend hk]

/-- There is a cube consistent with any restriction (fill `⋆` with `false`). -/
lemma consSet_nonempty {N : ℕ} (π : Restr N) : (consSet π).Nonempty := by
  refine ⟨fun i => (π i).getD false, ?_⟩
  rw [mem_consSet, consistent_iff]
  intro i
  cases h : π i with
  | none => simp [h]
  | some c => simp [h]

lemma card_consSet_pos {N : ℕ} (π : Restr N) : 0 < (consSet π).card :=
  Finset.card_pos.mpr (consSet_nonempty π)

/-- Flipping coordinate `k`. -/
def flipK {N : ℕ} (k : Fin N) (x : Cube N) : Cube N :=
  Function.update x k (!x k)

lemma flipK_apply_ne {N : ℕ} {k i : Fin N} (hik : i ≠ k) (x : Cube N) :
    flipK k x i = x i := by
  simp [flipK, Function.update, hik]

lemma flipK_apply_self {N : ℕ} (k : Fin N) (x : Cube N) : flipK k x k = !x k := by
  simp [flipK]

lemma flipK_flipK {N : ℕ} (k : Fin N) (x : Cube N) : flipK k (flipK k x) = x := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [flipK_apply_self]
  · rw [flipK_apply_ne hik, flipK_apply_ne hik]

/-- Flipping a free coordinate preserves `π`-consistency (when `π k = none`). -/
lemma consistent_flipK {N : ℕ} {π : Restr N} {k : Fin N} (hk : π k = none)
    {x : Cube N} (hx : π.Consistent x) : π.Consistent (flipK k x) := by
  rw [consistent_iff] at hx ⊢
  intro i
  by_cases hik : i = k
  · subst hik
    rw [hk]
    simp [flipK_apply_self]
  · rw [flipK_apply_ne hik]
    exact hx i

/-- The two halves of the `π`-consistent cubes (split by `x k`) have equal cardinalities. -/
lemma card_filter_eq_card_filter {N : ℕ} {π : Restr N} {k : Fin N} (hk : π k = none) :
    ((consSet π).filter (fun x => x k = false)).card =
      ((consSet π).filter (fun x => x k = true)).card := by
  refine Finset.card_bij (fun x _ => flipK k x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_consSet] at hx ⊢
    refine ⟨consistent_flipK hk hx.1, ?_⟩
    rw [flipK_apply_self, hx.2]
    rfl
  · intro x₁ _ x₂ _ h
    have h2 := congrArg (flipK k) h
    rwa [flipK_flipK, flipK_flipK] at h2
  · intro y hy
    simp only [mem_filter, mem_consSet] at hy
    refine ⟨flipK k y, ?_, flipK_flipK k y⟩
    simp only [mem_filter, mem_consSet]
    refine ⟨consistent_flipK hk hy.1, ?_⟩
    rw [flipK_apply_self, hy.2]
    rfl

/-- `Wpi` of an extended restriction at the extended coordinate is `0`. -/
lemma wpi_extend_self {N t d : ℕ} (A : ParallelQueryAlg N t d) (π : Restr N)
    (k : Fin N) (b : Bool) : A.Wpi (π.extend k b) k = 0 := by
  unfold ParallelQueryAlg.Wpi
  simp [Restr.extend]

/-- `Wpi` of an extended restriction at a fixed coordinate is `0`. -/
lemma wpi_eq_zero_of_isSome {N t d : ℕ} (A : ParallelQueryAlg N t d) {π : Restr N}
    {i : Fin N} (h : (π i).isSome) : A.Wpi π i = 0 := by
  unfold ParallelQueryAlg.Wpi
  simp [h]

lemma wpi_of_not_isSome {N t d : ℕ} (A : ParallelQueryAlg N t d) {π : Restr N}
    {i : Fin N} (h : ¬ (π i).isSome) :
    A.Wpi π i = (∑ x ∈ consSet π, A.W i x) / (consSet π).card := by
  unfold ParallelQueryAlg.Wpi
  simp only [h, ↓reduceIte]
  rfl

/-- **Splitting lemma for `Wpi`** (the linearity step): averaging the two extensions
of a free coordinate `k` recovers `Wpi π i` for `i ≠ k`, and `0` for `i = k`. -/
lemma wpi_split {N t d : ℕ} (A : ParallelQueryAlg N t d) (π : Restr N) {k : Fin N}
    (hk : π k = none) (i : Fin N) :
    (A.Wpi (π.extend k false) i + A.Wpi (π.extend k true) i) / 2 =
      if i = k then 0 else A.Wpi π i := by
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    rw [wpi_extend_self, wpi_extend_self]
    ring
  · simp only [hik, ↓reduceIte]
    by_cases hπi : (π i).isSome
    · have h1 : (π.extend k false) i = π i := by
        simp [Restr.extend, Function.update, hik]
      have h2 : (π.extend k true) i = π i := by
        simp [Restr.extend, Function.update, hik]
      rw [wpi_eq_zero_of_isSome A (by rw [h1]; exact hπi),
        wpi_eq_zero_of_isSome A (by rw [h2]; exact hπi),
        wpi_eq_zero_of_isSome A hπi]
      ring
    · have h1 : ¬ ((π.extend k false) i).isSome := by
        simp [Restr.extend, Function.update, hik, hπi]
      have h2 : ¬ ((π.extend k true) i).isSome := by
        simp [Restr.extend, Function.update, hik, hπi]
      rw [wpi_of_not_isSome A h1, wpi_of_not_isSome A h2, wpi_of_not_isSome A hπi]
      -- consistently-filtered sets for the extensions
      rw [consSet_extend hk, consSet_extend hk]
      -- cardinalities: the two halves have equal card C, and C₀ = 2C
      have hcard : ((consSet π).filter (fun x => x k = false)).card =
          ((consSet π).filter (fun x => x k = true)).card := card_filter_eq_card_filter hk
      have hpos_f : (0 : ℝ) < (((consSet π).filter (fun x => x k = false)).card : ℝ) := by
        obtain ⟨x₀, hx₀⟩ := consSet_nonempty π
        rw [mem_consSet] at hx₀
        have hx : ∃ y ∈ (consSet π).filter (fun x => x k = false), True := by
          cases hxk : x₀ k with
          | false =>
            exact ⟨x₀, by simp [mem_filter, mem_consSet, hx₀, hxk], trivial⟩
          | true =>
            refine ⟨flipK k x₀, ?_, trivial⟩
            simp only [mem_filter, mem_consSet]
            refine ⟨consistent_flipK hk hx₀, ?_⟩
            simp [flipK_apply_self, hxk]
        obtain ⟨y, hy, -⟩ := hx
        exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
      -- the full consistent set splits into the two halves
      have hfilter_true : (consSet π).filter (fun x => ¬ x k = false) =
          (consSet π).filter (fun x => x k = true) := by
        refine Finset.filter_congr (fun x _ => ?_)
        cases x k <;> simp
      have hcardfull : (consSet π).card =
          ((consSet π).filter (fun x => x k = false)).card +
            ((consSet π).filter (fun x => x k = true)).card := by
        rw [← hfilter_true]
        exact (Finset.card_filter_add_card_filter_not (s := consSet π)
          (p := fun x => x k = false)).symm
      have hsplitsum : ∑ x ∈ consSet π, A.W i x =
          (∑ x ∈ (consSet π).filter (fun x => x k = false), A.W i x) +
            ∑ x ∈ (consSet π).filter (fun x => x k = true), A.W i x := by
        rw [← hfilter_true]
        exact (Finset.sum_filter_add_sum_filter_not (consSet π)
          (fun x => x k = false) (fun x => A.W i x)).symm
      have hcR : (((consSet π).filter (fun x => x k = false)).card : ℝ) ≠ 0 := ne_of_gt hpos_f
      have hcardR : ((consSet π).card : ℝ) =
          2 * (((consSet π).filter (fun x => x k = false)).card : ℝ) := by
        rw [hcardfull, hcard]
        push_cast
        ring
      have hcardRtrue : (((consSet π).filter (fun x => x k = true)).card : ℝ) =
          (((consSet π).filter (fun x => x k = false)).card : ℝ) := by exact_mod_cast hcard.symm
      rw [hsplitsum, hcardR, hcardRtrue]
      field_simp

/-- **Proposition 9.1** (Simulate makes progress in expectation): querying a free
coordinate `k` at `π` drops the expected progress measure by `Wpi π k`. Summing
`wpi_split` over all coordinates. -/
theorem proposition_9_1_proved : ∀ (N t : ℕ) (A : ParallelQueryAlg N 1 t) (π : Restr N) (k : Fin N),
    π k = none →
      (A.Ppi (π.extend k false) + A.Ppi (π.extend k true)) / 2 = A.Ppi π - A.Wpi π k := by
  intro N t A π k hk
  unfold ParallelQueryAlg.Ppi
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  simp_rw [wpi_split A π hk]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, zero_add]
  have herase : ∑ i ∈ Finset.univ.erase k, (if i = k then (0 : ℝ) else A.Wpi π i) =
      ∑ i ∈ Finset.univ.erase k, A.Wpi π i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [herase]
  have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ A.Wpi π i) (Finset.mem_univ k)
  linarith

end QSpeedupDepth

theorem solution : ∀ (N t : ℕ) (A : QSpeedupDepth.ParallelQueryAlg N 1 t)
    (π : QSpeedupDepth.Restr N) (k : Fin N),
    π k = none →
      (A.Ppi (π.extend k false) + A.Ppi (π.extend k true)) / 2 = A.Ppi π - A.Wpi π k :=
  QSpeedupDepth.proposition_9_1_proved
