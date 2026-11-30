-- Prove2me | solution 2 for CirclePackingConstants.c_all
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:31:54.599925+00:00
-- url     : https://prove2.me/submissions/da318f96-c61e-4532-b7ef-980591070a1c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Theorems.hex_38.hex_98.Thm_CirclePackingConstants_c_n_two
import Theorems.hex_e4.hex_20.Thm_CirclePackingConstants_c_n_three
import Theorems.hex_6b.hex_99.Thm_CirclePackingConstants_c_n_four
import Theorems.hex_f8.hex_da.Thm_CirclePackingConstants_c_n_five
import Theorems.hex_31.hex_2c.Thm_CirclePackingConstants_c_n_six
import Theorems.hex_ac.hex_35.Thm_CirclePackingConstants_c_n_seven
import Theorems.hex_84.hex_6a.Thm_CirclePackingConstants_c_n_eight
import Theorems.hex_a8.hex_06.Thm_CirclePackingConstants_c_n_nine
import Theorems.hex_b4.hex_7e.Thm_CirclePackingConstants_sixteen_unit_square_close_pair
import Theorems.hex_d6.hex_84.Thm_CirclePackingConstants_twentyfive_unit_square_close_pair
import Theorems.hex_14.hex_7b.Thm_CirclePackingConstants_thirty_six_unit_square_close_pair
import Theorems.hex_90.hex_1d.Thm_CirclePackingConstants_r_n_eq_of_sharp_unit_square_separation

namespace CirclePackingMissionGrid
open CirclePackingConstants

private theorem integer_gap {a b : ℕ} (h : a ≠ b) : (1:ℝ) ≤ ((a:ℝ)-b)^2 := by
  rcases lt_or_gt_of_ne h with lt | gt
  · have step : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1≤ b by omega)
    nlinarith [sq_nonneg ((a:ℝ)-b+1)]
  · have step : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1≤ a by omega)
    nlinarith [sq_nonneg ((a:ℝ)-b-1)]

private theorem square_area (s : ℕ) (hs : 0< s)
    (upper : ∀ p : Fin ((s+1)*(s+1)) → Point,
      (∀ i, 0≤ (p i).1 ∧ (p i).1≤1 ∧ 0≤ (p i).2 ∧ (p i).2≤1) →
      ∃ i j, i≠j ∧ sqDist (p i) (p j) ≤ (1/(s:ℝ))^2) :
    c_n ((s+1)*(s+1)) = Real.pi/4 := by
  have pos : (0:ℝ)< s := by exact_mod_cast hs
  let d : ℝ := 1/(s:ℝ)
  have hd : 0≤ d := by dsimp [d]; positivity
  have unit : (s:ℝ)*d=1 := by dsimp [d]; field_simp
  let idx : Fin ((s+1)*(s+1)) ≃ Fin (s+1) × Fin (s+1) := finProdFinEquiv.symm
  let grid (i : Fin ((s+1)*(s+1))) : Point :=
    (((idx i).1.val:ℝ)*d,((idx i).2.val:ℝ)*d)
  have coord (a : Fin (s+1)) : 0≤ (a.val:ℝ)*d ∧ (a.val:ℝ)*d≤1 := by
    have bound : (a.val:ℝ)≤ s := by exact_mod_cast (show a.val≤ s by omega)
    exact ⟨mul_nonneg (by positivity) hd,(mul_le_mul_of_nonneg_right bound hd).trans_eq unit⟩
  have box (i) : 0≤ (grid i).1 ∧ (grid i).1≤1 ∧ 0≤ (grid i).2 ∧ (grid i).2≤1 :=
    ⟨(coord (idx i).1).1,(coord (idx i).1).2,coord (idx i).2⟩
  have sep (i j) (ne : i≠j) : d^2≤ sqDist (grid i) (grid j) := by
    have diff : (idx i).1.val ≠ (idx j).1.val ∨ (idx i).2.val ≠ (idx j).2.val := by
      by_contra! equal
      exact ne (idx.injective (Prod.ext (Fin.ext equal.1) (Fin.ext equal.2)))
    have base : 1≤ (((idx i).1.val:ℝ)-(idx j).1.val)^2+(((idx i).2.val:ℝ)-(idx j).2.val)^2 := by
      rcases diff with h | h
      · linarith [integer_gap h,sq_nonneg (((idx i).2.val:ℝ)-(idx j).2.val)]
      · linarith [integer_gap h,sq_nonneg (((idx i).1.val:ℝ)-(idx j).1.val)]
    calc
      d^2 = 1*d^2 := by ring
      _ ≤ ((((idx i).1.val:ℝ)-(idx j).1.val)^2+(((idx i).2.val:ℝ)-(idx j).2.val)^2)*d^2 :=
        mul_le_mul_of_nonneg_right base (sq_nonneg d)
      _ = sqDist (grid i) (grid j) := by dsimp [sqDist,grid]; ring
  have radius := r_n_eq_of_sharp_unit_square_separation hd ⟨grid,box,sep⟩ upper
  unfold c_n
  rw [radius]
  dsimp [d]
  push_cast
  field_simp [ne_of_gt pos,show (s:ℝ)+1≠0 by positivity]
  <;> ring

end CirclePackingMissionGrid

open CirclePackingConstants CirclePackingMissionGrid

theorem solution :
    c_n 2 = Real.pi * (3 - 2 * Real.sqrt 2) ∧
    c_n 3 = 3 * Real.pi *
      ((Real.sqrt 6 - Real.sqrt 2) /
        (2 * (1 + (Real.sqrt 6 - Real.sqrt 2)))) ^ 2 ∧
    c_n 4 = Real.pi / 4 ∧
    c_n 5 = 5 * Real.pi *
      (((1 / Real.sqrt 2) / (2 * (1 + 1 / Real.sqrt 2)))) ^ 2 ∧
    c_n 6 = 6 * Real.pi *
      (((Real.sqrt 13 / 6) / (2 * (1 + Real.sqrt 13 / 6)))) ^ 2 ∧
    c_n 7 = 7 * Real.pi *
      (((4 - 2 * Real.sqrt 3) / (2 * (1 + (4 - 2 * Real.sqrt 3))))) ^ 2 ∧
    c_n 8 = 8 * Real.pi *
      (((Real.sqrt (2 - Real.sqrt 3)) /
        (2 * (1 + Real.sqrt (2 - Real.sqrt 3))))) ^ 2 ∧
    c_n 9 = Real.pi / 4 ∧
    c_n 16 = Real.pi / 4 ∧
    c_n 25 = Real.pi / 4 ∧
    c_n 36 = Real.pi / 4 := by
  refine ⟨c_n_two,c_n_three,c_n_four,c_n_five,c_n_six,c_n_seven,c_n_eight,c_n_nine,?_,?_,?_⟩
  · apply square_area 3 (by decide)
    intro p hp
    obtain ⟨i,j,ne,le⟩ := sixteen_unit_square_close_pair p hp
    exact ⟨i,j,ne,by norm_num at le ⊢; exact le⟩
  · apply square_area 4 (by decide)
    intro p hp
    obtain ⟨i,j,ne,le⟩ := twentyfive_unit_square_close_pair p hp
    exact ⟨i,j,ne,by norm_num at le ⊢; exact le⟩
  · apply square_area 5 (by decide)
    intro p hp
    obtain ⟨i,j,ne,le⟩ := thirty_six_unit_square_close_pair p hp
    exact ⟨i,j,ne,by norm_num at le ⊢; exact le⟩
