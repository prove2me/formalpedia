-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF1e.out_side
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:21:43.033162+00:00
-- url     : https://prove2.me/submissions/0cfdec7f-bbe1-4bbe-b6b2-9bd96198b51e

import Theorems.hex_0b.hex_ed.Thm_Tile_Construction_Select_Select_BF1e_out_side_left_0
import Theorems.hex_70.hex_40.Thm_Tile_Construction_Select_Select_BF1e_out_side_left_1
import Theorems.hex_cb.hex_90.Thm_Tile_Construction_Select_Select_BF1e_out_side_left_suffix
import Theorems.hex_fc.hex_a9.Thm_Tile_Construction_Select_Select_BF1e_out_side_right_0
import Theorems.hex_48.hex_cf.Thm_Tile_Construction_Select_Select_BF1e_out_side_right_1
import Theorems.hex_d7.hex_a0.Thm_Tile_Construction_Select_Select_BF1e_out_side_right_suffix

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.BF1eOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem all_of_chunks {α : Type} (p : α → Bool) (k : ℕ) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n * k →
      (∀ i < n, ((l.drop (i * k)).take k).all p = true) → l.all p = true := by
  intro n
  induction n with
  | zero =>
      intro l hl _
      have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst this; rfl
  | succ n ih =>
      intro l hl h
      rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by omega), ih _ ?_ fun i hi => ?_⟩
      · simp only [List.length_drop]
        have : (n + 1) * k = n * k + k := Nat.succ_mul n k
        omega
      · have := h (i + 1) (by omega)
        rwa [List.drop_drop, show k + i * k = (i + 1) * k by rw [Nat.succ_mul]; omega]

private theorem out_side_all_of_ranges {α : Type} (p : α → Bool) (l : List α)
    (h0 : (((l.take 256).drop (0 * 128)).take 128).all p = true)
    (h1 : (((l.take 256).drop (1 * 128)).take 128).all p = true)
    (h2 : (l.drop 256).all p = true) :
    l.all p = true := by
  have hp : (l.take 256).all p = true := by
    refine all_of_chunks p 128 2 _ ?_ ?_
    · rw [List.length_take]
      omega
    · intro i hi
      match i, hi with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | _ + 2, h => exact absurd h (by omega)
  rw [← List.take_append_drop 256 l, List.all_append, Bool.and_eq_true]
  exact ⟨hp, h2⟩

/-- **The side-`1` OUT code table against the side-`0` one** (`Data.outSideB`): past
the two digits the codes are those of `BF.outCode` with the digit value relabelled, at
the same table states, outside `diffStates`; the codes before the second digit pass the
symbol and end checks. -/
theorem out_side_proof :
    Data.outSideB 1 diffStates data keyBterm (outCodeOf outCode) (outCodeOf BF.outCode) =
      true := by
  unfold Data.outSideB
  rw [Bool.and_eq_true]
  exact ⟨out_side_all_of_ranges _ _ out_side_left_0 out_side_left_1 out_side_left_suffix,
    out_side_all_of_ranges _ _ out_side_right_0 out_side_right_1 out_side_right_suffix⟩

end Tile.Construction.Select.Select.BF1e



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF1e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    Data.outSideB 1 diffStates data keyBterm (outCodeOf outCode) (outCodeOf BF.outCode) =
      true :=
  @Tile.Construction.Select.Select.BF1e.out_side_proof
end
