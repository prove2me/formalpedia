-- Prove2me | solution 1 for CirclePackingConstants.touch_four_sides
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:13:37.838941+00:00
-- url     : https://prove2.me/submissions/05d9f4cc-fcc6-4f20-8739-d72540aa92ad

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

set_option autoImplicit false

namespace CirclePackingConstants

private theorem expand_coordinate {ι : Type} [Fintype ι]
    (i0 i1 : ι) (hne : i1 ≠ i0) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    ∃ v : ι → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
      (∃ i, v i = 0) ∧ (∃ i, v i = 1) ∧
      ∀ i j, (u i - u j) ^ 2 ≤ (v i - v j) ^ 2 := by
  classical
  obtain ⟨lo, -, hlo⟩ := Finset.exists_min_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  obtain ⟨hi, -, hhi⟩ := Finset.exists_max_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  have lower (i : ι) : u lo ≤ u i := hlo i (Finset.mem_univ _)
  have upper (i : ι) : u i ≤ u hi := hhi i (Finset.mem_univ _)
  by_cases heq : u hi = u lo
  · let v (i : ι) : ℝ := if i = i0 then 0 else 1
    refine ⟨v, fun i => ?_, ⟨i0, by simp [v]⟩, ⟨i1, by simp [v, hne]⟩, fun i j => ?_⟩
    · by_cases h : i = i0 <;> simp [v, h]
    · have hu_i : u i = u lo := le_antisymm (heq ▸ upper i) (lower i)
      have hu_j : u j = u lo := le_antisymm (heq ▸ upper j) (lower j)
      rw [hu_i, hu_j, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  · let width := u hi - u lo
    have hwidth : 0 < width := sub_pos.mpr (lt_of_le_of_ne (upper lo) (Ne.symm heq))
    have hwidth' : width ≤ 1 := by dsimp [width]; linarith [(hu hi).2, (hu lo).1]
    let v (i : ι) : ℝ := (u i - u lo) / width
    refine ⟨v, fun i => ⟨div_nonneg (sub_nonneg.mpr (lower i)) hwidth.le, ?_⟩,
      ⟨lo, by simp [v]⟩, ⟨hi, div_self (ne_of_gt hwidth)⟩, fun i j => ?_⟩
    · exact (div_le_one hwidth).mpr (sub_le_sub_right (upper i) _)
    · have habs : |u i - u j| ≤ |v i - v j| := by
        dsimp [v]
        rw [← sub_div]
        have hs : u i - u lo - (u j - u lo) = u i - u j := by ring
        rw [hs, abs_div, abs_of_pos hwidth, le_div_iff₀ hwidth]
        exact mul_le_of_le_one_right (abs_nonneg _) hwidth'
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u i - u j), abs_nonneg (v i - v j)]) habs

/-- Independent coordinate expansions produce a configuration touching all four sides. -/
theorem normalize_four_sides (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin n → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  obtain ⟨x, hx, hx0, hx1, hd_x⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).1) (fun i => ⟨(hp i).1, (hp i).2.1⟩)
  obtain ⟨y, hy, hy0, hy1, hd_y⟩ :=
    expand_coordinate i0 i1 hne (fun i => (p i).2) (fun i => (hp i).2.2)
  exact ⟨fun i => (x i, y i), fun i => ⟨(hx i).1, (hx i).2, hy i⟩,
    hx0, hx1, hy0, hy1, fun i j => add_le_add (hd_x i j) (hd_y i j)⟩

theorem thirty_six_touch_four_sides
    (p : Fin 36 → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin 36 → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) :=
  normalize_four_sides 36 (by decide) p hp

end CirclePackingConstants

open CirclePackingConstants

theorem solution (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ q : Fin n → Point,
      (∀ i, 0 ≤ (q i).1 ∧ (q i).1 ≤ 1 ∧ 0 ≤ (q i).2 ∧ (q i).2 ≤ 1) ∧
      (∃ i, (q i).1 = 0) ∧ (∃ i, (q i).1 = 1) ∧
      (∃ i, (q i).2 = 0) ∧ (∃ i, (q i).2 = 1) ∧
      ∀ i j, sqDist (p i) (p j) ≤ sqDist (q i) (q j) := normalize_four_sides n hn p hp
