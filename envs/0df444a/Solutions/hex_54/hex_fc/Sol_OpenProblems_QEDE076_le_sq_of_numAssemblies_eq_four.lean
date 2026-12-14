-- Prove2me | solution 1 for OpenProblems.QEDE076.le_sq_of_numAssemblies_eq_four
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:35:23.865804+00:00
-- url     : https://prove2.me/submissions/7b38b001-1546-4390-9cf9-3142398335de

import Mathlib
import Definitions.hex_10.hex_f2.Def_QED_E076

open OpenProblems.QEDE076

namespace QEDE076Rot

variable {n k : ℕ}

/-- `Fits` is symmetric: a tab meets a blank of the same type. -/
theorem fits_symm {x y : Label k} (h : Fits x y) : Fits y x := by
  obtain ⟨t, b, hx, hy⟩ := h
  exact ⟨t, !b, hy, by simpa using hx⟩

/-- Clockwise quarter turn of the grid: the cell in row `i`, column `j`
goes to row `j`, column `n-1-i`. -/
def rotc (n : ℕ) : Cell n ≃ Cell n where
  toFun c := (c.2, c.1.rev)
  invFun c := (c.2.rev, c.1)
  left_inv := by rintro ⟨i, j⟩; simp
  right_inv := by rintro ⟨i, j⟩; simp

@[simp] theorem rotc_symm_apply (c : Cell n) : (rotc n).symm c = (c.2.rev, c.1) := rfl

/-- One clockwise quarter turn of a labelling of the grid. -/
def rot1 (L : Cell n → Fin 4 → Label k) : Cell n → Fin 4 → Label k :=
  fun c d => L ((rotc n).symm c) (d - 1)

/-- A quarter turn carries border sides to border sides. -/
theorem onBorder_rot (c : Cell n) (d : Fin 4) :
    OnBorder ((rotc n).symm c) (d - 1) ↔ OnBorder c d := by
  obtain ⟨a, b⟩ := c
  have hb := b.isLt
  have ha := a.isLt
  fin_cases d <;>
    simp [OnBorder, rotc, Fin.val_rev, show (-1 : Fin 4) = 3 from rfl] <;> omega

/-- Rotating a valid labelling gives a valid labelling. -/
theorem valid_rot1 {L : Cell n → Fin 4 → Label k} (h : Valid L) : Valid (rot1 L) := by
  obtain ⟨hb, hh, hv⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro c d
    show L ((rotc n).symm c) (d - 1) = none ↔ OnBorder c d
    rw [hb]
    exact onBorder_rot c d
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
    simp only at h1 h2
    subst h1
    show Fits (L ((rotc n).symm (a, b)) (1 - 1)) (L ((rotc n).symm (a, b')) (3 - 1))
    have e1 : (1 - 1 : Fin 4) = 0 := rfl
    have e2 : (3 - 1 : Fin 4) = 2 := rfl
    rw [e1, e2, rotc_symm_apply, rotc_symm_apply]
    refine fits_symm (hv (b'.rev, a) (b.rev, a) rfl ?_)
    have hb' := b'.isLt
    simp only [Fin.val_rev]
    omega
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2
    simp only at h1 h2
    subst h1
    show Fits (L ((rotc n).symm (a, b)) (2 - 1)) (L ((rotc n).symm (a', b)) (0 - 1))
    have e1 : (2 - 1 : Fin 4) = 1 := rfl
    have e2 : (0 - 1 : Fin 4) = 3 := rfl
    rw [e1, e2, rotc_symm_apply, rotc_symm_apply]
    exact hh (b.rev, a) (b.rev, a') rfl h2

/-- Every iterate of a quarter turn preserves validity. -/
theorem valid_iter_rot1 {L : Cell n → Fin 4 → Label k} (h : Valid L) (m : ℕ) :
    Valid (rot1^[m] L) := by
  induction m with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact valid_rot1 ih

/-- The assembly that rotates the whole square clockwise by `q` quarter turns. -/
def rotAsm (n : ℕ) (q : Fin 4) : Equiv.Perm (Cell n) × (Cell n → Fin 4) :=
  ((rotc n) ^ (q : ℕ), fun _ => q)

theorem symm_pow_succ (m : ℕ) (c : Cell n) :
    ((rotc n) ^ (m + 1)).symm c = ((rotc n) ^ m).symm ((rotc n).symm c) := by
  rw [pow_succ']; rfl

theorem iter_rot1 (L : Cell n → Fin 4 → Label k) (m : ℕ) (c : Cell n) (d : Fin 4) :
    rot1^[m] L c d = L (((rotc n) ^ m).symm c) ((fun e : Fin 4 => e - 1)^[m] d) := by
  induction m generalizing c d with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    show (rot1^[m] L) ((rotc n).symm c) (d - 1) = _
    rw [ih, symm_pow_succ, Function.iterate_succ_apply]

theorem sub_one_iterate (q d : Fin 4) : (fun e : Fin 4 => e - 1)^[(q : ℕ)] d = d - q := by
  revert q d; decide

theorem placed_rotAsm (side : Cell n → Fin 4 → Label k) (q : Fin 4) :
    placed side (rotAsm n q) = rot1^[(q : ℕ)] side := by
  funext c d
  rw [iter_rot1, sub_one_iterate]
  rfl

/-- The whole-square rotations of a valid jigsaw are valid assemblies. -/
theorem valid_placed_rotAsm {side : Cell n → Fin 4 → Label k} (h : Valid side) (q : Fin 4) :
    Valid (placed side (rotAsm n q)) := by
  rw [placed_rotAsm]
  exact valid_iter_rot1 h _

/-- **Every valid n×n jigsaw has at least four assemblies**: the four rotations of the solved
one. -/
theorem four_le_numAssemblies (hn : 1 ≤ n) {side : Cell n → Fin 4 → Label k}
    (h : Valid side) : 4 ≤ numAssemblies side := by
  let c0 : Cell n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hinj : Function.Injective
      (fun q : Fin 4 => (⟨rotAsm n q, valid_placed_rotAsm h q⟩ :
        {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)})) := by
    intro q q' hqq
    have h2 := congrArg
      (fun x : {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)} =>
        (x.1).2 c0) hqq
    simpa [rotAsm] using h2
  have hc := Nat.card_le_card_of_injective _ hinj
  simpa [numAssemblies] using hc

end QEDE076Rot

open OpenProblems.QEDE076
open QEDE076Rot

namespace QEDE076Low

variable {n k : ℕ}

/-- Swapping two pieces that carry the same labels, with no turn. -/
def swapAsm (p q : Cell n) : Equiv.Perm (Cell n) × (Cell n → Fin 4) :=
  (Equiv.swap p q, fun _ => 0)

/-- If two pieces carry identical labels, swapping them leaves the grid unchanged. -/
theorem placed_swapAsm {side : Cell n → Fin 4 → Label k} {p q : Cell n}
    (hpq : side p = side q) : placed side (swapAsm p q) = side := by
  funext c d
  show side ((Equiv.swap p q).symm c) (d - 0) = side c d
  rw [sub_zero, Equiv.symm_swap]
  rcases eq_or_ne c p with rfl | hcp
  · rw [Equiv.swap_apply_left, hpq]
  · rcases eq_or_ne c q with rfl | hcq
    · rw [Equiv.swap_apply_right, hpq]
    · rw [Equiv.swap_apply_of_ne_of_ne hcp hcq]

/-- A jigsaw with two identically labelled pieces has a fifth assembly. -/
theorem five_le_numAssemblies (hn : 1 ≤ n) {side : Cell n → Fin 4 → Label k}
    (h : Valid side) {p q : Cell n} (hne : p ≠ q) (hpq : side p = side q) :
    5 ≤ numAssemblies side := by
  classical
  let c0 : Cell n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hswap : Valid (placed side (swapAsm p q)) := by rw [placed_swapAsm hpq]; exact h
  let S := {a : Equiv.Perm (Cell n) × (Cell n → Fin 4) // Valid (placed side a)}
  let F : Fin 5 → S := fun i =>
    if hi : (i : ℕ) = 4 then ⟨swapAsm p q, hswap⟩
    else ⟨rotAsm n ⟨(i : ℕ), by omega⟩, valid_placed_rotAsm h _⟩
  have hsnd : ∀ a : S, True := fun _ => trivial
  have hinj : Function.Injective F := by
    intro i j hij
    by_cases hi : (i : ℕ) = 4 <;> by_cases hj : (j : ℕ) = 4
    · exact Fin.ext (hi.trans hj.symm)
    · -- swap = rotation: compare the turn functions, then the permutations
      exfalso
      simp only [F, dif_pos hi, dif_neg hj] at hij
      have h2 := congrArg (fun x : S => (x.1).2 c0) hij
      simp only [swapAsm, rotAsm] at h2
      have hj0 : (j : ℕ) = 0 := by
        have := congrArg Fin.val h2
        simpa using this.symm
      have h1 := congrArg (fun x : S => (x.1).1 p) hij
      simp only [swapAsm, rotAsm, hj0] at h1
      rw [Equiv.swap_apply_left] at h1
      exact hne (by simpa using h1.symm)
    · exfalso
      simp only [F, dif_neg hi, dif_pos hj] at hij
      have h2 := congrArg (fun x : S => (x.1).2 c0) hij
      simp only [swapAsm, rotAsm] at h2
      have hi0 : (i : ℕ) = 0 := by
        have := congrArg Fin.val h2
        simpa using this
      have h1 := congrArg (fun x : S => (x.1).1 p) hij
      simp only [swapAsm, rotAsm, hi0] at h1
      rw [Equiv.swap_apply_left] at h1
      exact hne (by simpa using h1)
    · simp only [F, dif_neg hi, dif_neg hj] at hij
      have h2 := congrArg (fun x : S => (x.1).2 c0) hij
      simp only [rotAsm] at h2
      have h3 : (i : ℕ) = (j : ℕ) := congrArg (fun z : Fin 4 => (z : ℕ)) h2
      exact Fin.ext h3
  have hc := Nat.card_le_card_of_injective _ hinj
  simpa [numAssemblies, S] using hc

/-- **In a uniquely assembling jigsaw all pieces carry different labels.** -/
theorem side_injective (hn : 1 ≤ n) {side : Cell n → Fin 4 → Label k}
    (h : Valid side) (h4 : numAssemblies side = 4) : Function.Injective side := by
  intro p q hpq
  by_contra hne
  have := five_le_numAssemblies hn h hne hpq
  omega

/-- **Counting lower bound**: an n×n jigsaw with exactly four assemblies needs
`n ≤ (2k+1)^2` edge types, i.e. `k ≥ (√n - 1)/2`. -/
theorem sq_le_of_numAssemblies_eq_four (hn : 1 ≤ n) {side : Cell n → Fin 4 → Label k}
    (h : Valid side) (h4 : numAssemblies side = 4) : n ≤ (2 * k + 1) ^ 2 := by
  have hinj := side_injective hn h h4
  have hcard : Nat.card (Cell n) ≤ Nat.card (Fin 4 → Label k) :=
    Nat.card_le_card_of_injective _ hinj
  have h1 : Nat.card (Cell n) = n ^ 2 := by
    simp [Cell, Nat.card_eq_fintype_card, sq]
  have h2 : Nat.card (Fin 4 → Label k) = (2 * k + 1) ^ 4 := by
    simp [Label, Nat.card_eq_fintype_card]; ring
  rw [h1, h2] at hcard
  nlinarith [hcard, sq_nonneg n, sq_nonneg (2*k+1)]

end QEDE076Low


open OpenProblems.QEDE076 in
theorem solution {n k : ℕ} (hn : 1 ≤ n) (side : Cell n → Fin 4 → Label k)
    (h : Valid side) (h4 : numAssemblies side = 4) : n ≤ (2 * k + 1) ^ 2 :=
  QEDE076Low.sq_le_of_numAssemblies_eq_four hn h h4

