-- Prove2me | solution 1 for LangtonsAnt.lin_upd
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:28.63235+00:00
-- url     : https://prove2.me/submissions/a85c5e4e-e5ab-4544-b24c-ac22da0b150d

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam

/-
From the entries of a list of visited cells to cells of boxes.

An entry of `ListsMany.lean` stands for the cells `cell + Σ ν i · v i + j · dir`, where the sum runs
over the stretches that move the cell and `j` is restricted by the range of the entry. A box
(`CoverBox.lean`) has cells `c + Σ ρ k · V k` with free parameters `ρ k ≥ 0`. This file turns the
one into the other, for a family with `ns` stretches:

* the parameters `0, …, ns - 1` of the box are the numbers of periods of the stretches, and the
  parameter `ns` is the index `j` of the entry;
* for an entry of the block of a crossing of the stretch `i`, whose index is restricted by the
  number `ν i` of periods of that stretch, the parameter `i` of the box is `ν i - j`. This turns
  both ranges `0 ≤ j < ν i` and `1 ≤ j ≤ ν i` into free parameters (and admits `j = 0` and
  `j = ν i` in both cases, which does no harm). The other cells of the state depend on `ν i` as
  well, and are rewritten with `parCell`.

`kidCell_at` and `parCell_at` say that the cell of the entry and the other cells of the member
`ν` are the cells of the box for the parameters `kidNu`.
-/

namespace LangtonsAnt

/-! ### Cells -/

/-! ### Sums of the vectors of a box -/

theorem lin_congr {ν ν' : Nat → Nat} : ∀ (vs : List Cell) (i : Nat),
    (∀ k, i ≤ k → k < i + vs.length → ν k = ν' k) → lin ν i vs = lin ν' i vs
  | [], _, _ => rfl
  | v :: vs, i, h => by
    show Cell.nsmul (ν i) v + lin ν (i + 1) vs = Cell.nsmul (ν' i) v + lin ν' (i + 1) vs
    rw [h i (Nat.le_refl i) (by rw [List.length_cons]; omega),
      lin_congr vs (i + 1) (fun k h1 h2 => h k (by omega) (by rw [List.length_cons]; omega))]

/-! ### The stretches that move a cell, as vectors of parameters -/

/-! ### Entries -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (ν : Nat → Nat) (i₀ x : Nat) : ∀ (vs : List Cell) (m : Nat),
    lin (upd ν i₀ x) m vs + Cell.nsmul (ν i₀) (vecOf m vs i₀) = lin ν m vs + Cell.nsmul x (vecOf m vs i₀)
| [], _ => by
    show (⟨0, 0⟩ : Cell) + Cell.nsmul (ν i₀) ⟨0, 0⟩ = ⟨0, 0⟩ + Cell.nsmul x ⟨0, 0⟩
    rw [kd_nsmul_zero, kd_nsmul_zero]
  | v :: vs, m => by
    by_cases e : m = i₀
    · have h1 : upd ν i₀ x m = x := by rw [e]; exact upd_at ν i₀ x
      have h2 : lin (upd ν i₀ x) (m + 1) vs = lin ν (m + 1) vs :=
        lin_congr vs (m + 1) (fun k hk _ => by
          show (if k = i₀ then x else ν k) = ν k
          rw [if_neg (by omega)])
      have h3 : vecOf m (v :: vs) i₀ = v := by
        show (if m = i₀ then v else vecOf (m + 1) vs i₀) = v
        rw [if_pos e]
      show Cell.nsmul (upd ν i₀ x m) v + lin (upd ν i₀ x) (m + 1) vs + Cell.nsmul (ν i₀) (vecOf m (v :: vs) i₀)
        = Cell.nsmul (ν m) v + lin ν (m + 1) vs + Cell.nsmul x (vecOf m (v :: vs) i₀)
      rw [h1, h2, h3, e]
      apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
    · have h1 : upd ν i₀ x m = ν m := by
        show (if m = i₀ then x else ν m) = ν m
        rw [if_neg e]
      have h3 : vecOf m (v :: vs) i₀ = vecOf (m + 1) vs i₀ := by
        show (if m = i₀ then v else vecOf (m + 1) vs i₀) = vecOf (m + 1) vs i₀
        rw [if_neg e]
      have ih := solution ν i₀ x vs (m + 1)
      have hx := congrArg Cell.x ih
      have hy := congrArg Cell.y ih
      simp only [Cell.add_x, Cell.add_y] at hx hy
      show Cell.nsmul (upd ν i₀ x m) v + lin (upd ν i₀ x) (m + 1) vs + Cell.nsmul (ν i₀) (vecOf m (v :: vs) i₀)
        = Cell.nsmul (ν m) v + lin ν (m + 1) vs + Cell.nsmul x (vecOf m (v :: vs) i₀)
      rw [h1, h3]
      apply Cell.ext <;> simp only [Cell.add_x, Cell.add_y] <;> omega
