-- Prove2me | solution 1 for PvsNP.sum_bucket_crossings_eq_weighted
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T22:20:45.559809+00:00
-- url     : https://prove2.me/submissions/9afe4447-af0c-4dde-a61a-47df2176e8f1

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

private theorem bucket_cut_phase_count (width base load : ℕ)
    (positive : 0 < width) (short : load ≤ width) :
    Nat.card {shift : Fin width //
      (base + shift.val) / width < (base + shift.val + load) / width} = load := by
  let _ : NeZero width := ⟨Nat.ne_of_gt positive⟩
  have divides (position : ℕ) : position / width < (position + load) / width ↔
      width ≤ position % width + load := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le positive, Nat.succ_mul]
    have split : position / width * width + position % width = position := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod position width
    omega
  let start : Fin width := ⟨base % width, Nat.mod_lt _ positive⟩
  let rotate : Fin width ≃ Fin width := Equiv.addLeft start
  have rotatedValue (s : Fin width) : (rotate s).val = (base + s.val) % width := by
    change (start + s).val = _
    rw [Fin.val_add]
    change (base % width + s.val) % width = _
    exact Nat.mod_add_mod _ _ _
  let high : {r : Fin width // width ≤ r.val + load} ≃ Fin load := {
    toFun := fun r => ⟨r.val.val - (width - load), by
      have inside := r.val.isLt
      have large := r.property
      omega⟩
    invFun := fun i => ⟨⟨width - load + i.val, by have inside := i.isLt; omega⟩, by
      change width ≤ width - load + i.val + load
      omega⟩
    left_inv := fun r => Subtype.ext (Fin.ext (by have large := r.property; dsimp; omega))
    right_inv := fun i => Fin.ext (by dsimp; omega) }
  let separate : {shift : Fin width //
      (base + shift.val) / width < (base + shift.val + load) / width} ≃
      {r : Fin width // width ≤ r.val + load} :=
    Equiv.subtypeEquiv rotate (fun s => by rw [rotatedValue]; exact divides (base + s.val))
  rw [Nat.card_congr (separate.trans high), Nat.card_fin]

theorem solution {Edge : Type*} (edges : Finset Edge)
    (width : ℕ) (base load crossings : Edge → ℕ) (positive : 0 < width)
    (short : ∀ e ∈ edges, load e ≤ width) :
    (∑ shift : Fin width, ∑ e ∈ edges,
      if (base e + shift.val) / width < (base e + shift.val + load e) / width
      then crossings e else 0) = ∑ e ∈ edges, load e * crossings e := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e member
  have count := bucket_cut_phase_count width (base e) (load e) positive (short e member)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at count
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count]
  simp only [Nat.cast_id]
