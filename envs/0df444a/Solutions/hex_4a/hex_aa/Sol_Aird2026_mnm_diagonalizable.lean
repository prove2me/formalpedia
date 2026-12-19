-- Prove2me | solution 1 for Aird2026.mnm_diagonalizable
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:36:00.033038+00:00
-- url     : https://prove2.me/submissions/3df22bfa-32a2-43ad-9806-20edc33d869a

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

namespace C1

abbrev R (m : ℕ) := ZMod m

def Dg {m N : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod m)) : Prop :=
  ∃ (U V : (Matrix (Fin N) (Fin N) (ZMod m))ˣ) (d : Fin N → ZMod m),
    (U : Matrix (Fin N) (Fin N) (ZMod m)) * A * (V : Matrix (Fin N) (Fin N) (ZMod m)) = Matrix.diagonal d

lemma Dg_of {m N : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod m)) (T S : (Matrix (Fin N) (Fin N) (ZMod m))ˣ)
    (h : Dg ((T : Matrix (Fin N) (Fin N) (ZMod m)) * A * (S : Matrix (Fin N) (Fin N) (ZMod m)))) : Dg A := by
  obtain ⟨U, V, d, h⟩ := h
  refine ⟨U * T, S * V, d, ?_⟩
  simp only [Units.val_mul]
  rw [← h]; simp only [Matrix.mul_assoc]

def elL {m n : ℕ} (c : Fin (n+1) → ZMod m) (s : ZMod m) : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m) :=
  Matrix.of fun i j => (if i = j then 1 else 0) + s * c i * (if j = 0 then 1 else 0)

lemma elL_mul {m n : ℕ} (c : Fin (n+1) → ZMod m) (s : ZMod m) (M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) (i j : Fin (n+1)) :
    (elL c s * M) i j = M i j + s * c i * M 0 j := by
  simp [elL, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, mul_assoc]

lemma elL_inv {m n : ℕ} (c : Fin (n+1) → ZMod m) (hc : c 0 = 0) :
    elL c 1 * elL c (-1) = 1 := by
  ext i j
  rw [elL_mul]
  simp only [elL, Matrix.of_apply, Matrix.one_apply, hc]
  by_cases h : j = 0
  · subst h; simp
  · have : (0 : Fin (n+1)) ≠ j := fun e => h e.symm
    simp [h, this]

lemma elL_inv' {m n : ℕ} (c : Fin (n+1) → ZMod m) (hc : c 0 = 0) :
    elL c (-1) * elL c 1 = 1 := by
  ext i j
  rw [elL_mul]
  simp only [elL, Matrix.of_apply, Matrix.one_apply, hc]
  by_cases h : j = 0
  · subst h; simp
  · have : (0 : Fin (n+1)) ≠ j := fun e => h e.symm
    simp [h, this]

def elU {m n : ℕ} (c : Fin (n+1) → ZMod m) (hc : c 0 = 0) : (Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m))ˣ :=
  ⟨elL c (-1), elL c 1, elL_inv' c hc, elL_inv c hc⟩

def elV {m n : ℕ} (c : Fin (n+1) → ZMod m) (hc : c 0 = 0) : (Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m))ˣ :=
  ⟨(elL c (-1))ᵀ, (elL c 1)ᵀ, by rw [← Matrix.transpose_mul, elL_inv c hc, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, elL_inv' c hc, Matrix.transpose_one]⟩

lemma elU_mul {m n : ℕ} (c : Fin (n+1) → ZMod m) (hc : c 0 = 0) (M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) (i j : Fin (n+1)) :
    ((elU c hc : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) * M) i j = M i j - c i * M 0 j := by
  show (elL c (-1) * M) i j = _
  rw [elL_mul]; ring

lemma mul_elV {m n : ℕ} (c : Fin (n+1) → ZMod m) (hc : c 0 = 0) (M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) (i j : Fin (n+1)) :
    (M * (elV c hc : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m))) i j = M i j - c j * M i 0 := by
  show (M * (elL c (-1))ᵀ) i j = _
  have : (M * (elL c (-1))ᵀ) i j = (elL c (-1) * Mᵀ) j i := by
    rw [← Matrix.transpose_apply (M * (elL c (-1))ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [this, elL_mul]; simp [Matrix.transpose_apply]; ring

def blk {m n : ℕ} (a : ZMod m) (B : Matrix (Fin n) (Fin n) (ZMod m)) : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m) :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => B i' j') j) i

lemma blk_mul {m n : ℕ} (a b : ZMod m) (B C : Matrix (Fin n) (Fin n) (ZMod m)) :
    blk a B * blk b C = blk (a * b) (B * C) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blk, Matrix.mul_apply, Fin.sum_univ_succ]

lemma blk_one {m n : ℕ} : blk (1 : ZMod m) (1 : Matrix (Fin n) (Fin n) (ZMod m)) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blk, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

def blkU {m n : ℕ} (U : (Matrix (Fin n) (Fin n) (ZMod m))ˣ) : (Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m))ˣ :=
  ⟨blk 1 (U : Matrix _ _ _), blk 1 ((U⁻¹ : (Matrix (Fin n) (Fin n) (ZMod m))ˣ) : Matrix _ _ _),
    by rw [blk_mul]; simp [blk_one], by rw [blk_mul]; simp [blk_one]⟩

lemma blk_diag {m n : ℕ} (a : ZMod m) (d : Fin n → ZMod m) :
    blk a (Matrix.diagonal d) = Matrix.diagonal (Fin.cons a d : Fin (n+1) → ZMod m) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blk, Matrix.diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]


lemma rem_eq {m : ℕ} [NeZero m] (b a : ZMod m) :
    b - (((b.val / a.val : ℕ) : ZMod m)) * a = (((b.val % a.val : ℕ)) : ZMod m) := by
  have h := congrArg (Nat.cast : ℕ → ZMod m) (Nat.div_add_mod b.val a.val)
  push_cast at h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  linear_combination (-1 : ZMod m) * h

lemma rem_ne {m : ℕ} [NeZero m] (b a : ZMod m) (ha : a ≠ 0) (h : b.val % a.val ≠ 0) :
    (((b.val % a.val : ℕ)) : ZMod m) ≠ 0 ∧ ((((b.val % a.val : ℕ)) : ZMod m)).val < a.val := by
  have hav : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero a).1 h0) ha
    · exact h0
  have hlt : b.val % a.val < a.val := Nat.mod_lt _ hav
  have hm : b.val % a.val < m := lt_trans hlt (ZMod.val_lt a)
  have hv : ((((b.val % a.val : ℕ)) : ZMod m)).val = b.val % a.val := ZMod.val_cast_of_lt hm
  refine ⟨?_, by rw [hv]; exact hlt⟩
  intro h0
  rw [h0, ZMod.val_zero] at hv
  exact h hv.symm

lemma piv {m n : ℕ} [NeZero m]
    (hD : ∀ B : Matrix (Fin n) (Fin n) (ZMod m), Dg B)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m)) (h0 : A 0 0 ≠ 0)
    (IH : ∀ A' : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m),
      (∃ i j, A' i j ≠ 0 ∧ (A' i j).val < (A 0 0).val) → Dg A') : Dg A := by
  set a := A 0 0 with ha
  let c : Fin (n+1) → ZMod m := fun i => if i = 0 then 0 else (((A i 0).val / a.val : ℕ) : ZMod m)
  have hc : c 0 = 0 := by simp [c]
  let T := elU c hc
  let A1 : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m) := (T : Matrix _ _ _) * A
  have hA1 : ∀ i j, A1 i j = A i j - c i * A 0 j := fun i j => elU_mul c hc A i j
  have hA1_00 : A1 0 0 = a := by rw [hA1]; simp [hc] <;> rfl
  have hA1_0j : ∀ j, A1 0 j = A 0 j := by intro j; rw [hA1]; simp [hc]
  by_cases h1 : ∃ i, i ≠ 0 ∧ (A i 0).val % a.val ≠ 0
  · obtain ⟨i, hi, hr⟩ := h1
    have hent : A1 i 0 = (((A i 0).val % a.val : ℕ) : ZMod m) := by
      rw [hA1, ← rem_eq]; simp [c, hi] <;> rfl
    obtain ⟨hne, hlt⟩ := rem_ne (A i 0) a h0 hr
    have := IH A1 ⟨i, 0, by rw [hent]; exact hne, by rw [hent]; exact hlt⟩
    have h' : Dg ((T : Matrix _ _ _) * A * ((1 : (Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m))ˣ) : Matrix _ _ _)) := by
      simpa [A1] using this
    exact Dg_of A T 1 h'
  push Not at h1
  have hcol : ∀ i, i ≠ 0 → A1 i 0 = 0 := by
    intro i hi
    have : A1 i 0 = (((A i 0).val % a.val : ℕ) : ZMod m) := by
      rw [hA1, ← rem_eq]; simp [c, hi] <;> rfl
    rw [this, h1 i hi]; simp
  let c' : Fin (n+1) → ZMod m := fun j => if j = 0 then 0 else (((A1 0 j).val / a.val : ℕ) : ZMod m)
  have hc' : c' 0 = 0 := by simp [c']
  let S := elV c' hc'
  let A2 : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m) := A1 * (S : Matrix _ _ _)
  have hA2 : ∀ i j, A2 i j = A1 i j - c' j * A1 i 0 := fun i j => mul_elV c' hc' A1 i j
  by_cases h2 : ∃ j, j ≠ 0 ∧ (A1 0 j).val % a.val ≠ 0
  · obtain ⟨j, hj, hr⟩ := h2
    have hent : A2 0 j = (((A1 0 j).val % a.val : ℕ) : ZMod m) := by
      rw [hA2, hA1_00]; have := rem_eq (A1 0 j) a; simp only [c', hj, if_false]; linear_combination this
    obtain ⟨hne, hlt⟩ := rem_ne (A1 0 j) a h0 hr
    have := IH A2 ⟨0, j, by rw [hent]; exact hne, by rw [hent]; exact hlt⟩
    exact Dg_of A T S this
  push Not at h2
  have hrow : ∀ j, j ≠ 0 → A2 0 j = 0 := by
    intro j hj
    have : A2 0 j = (((A1 0 j).val % a.val : ℕ) : ZMod m) := by
      rw [hA2, hA1_00]; have := rem_eq (A1 0 j) a; simp only [c', hj, if_false]; linear_combination this
    rw [this, h2 j hj]; simp
  have hcol2 : ∀ i, i ≠ 0 → A2 i 0 = 0 := by
    intro i hi; rw [hA2, hc']; simp [hcol i hi]
  have h200 : A2 0 0 = a := by rw [hA2, hc']; simp [hA1_00]
  have hblk : A2 = blk a (Matrix.of fun i j => A2 i.succ j.succ) := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blk, h200]
    · simp [blk, hrow _ (Fin.succ_ne_zero _)]
    · simp [blk, hcol2 _ (Fin.succ_ne_zero _)]
    · simp [blk]
  obtain ⟨U', V', d', hd'⟩ := hD (Matrix.of fun i j => A2 i.succ j.succ)
  refine ⟨blkU U' * T, S * blkU V', Fin.cons a d', ?_⟩
  have : (blkU U' : Matrix _ _ _) * A2 * (blkU V' : Matrix _ _ _) = Matrix.diagonal (Fin.cons a d' : Fin (n+1) → ZMod m) := by
    rw [hblk]
    show blk 1 _ * blk a _ * blk 1 _ = _
    rw [blk_mul, blk_mul, ← blk_diag, ← hd']
    simp
  rw [← this]
  simp only [Units.val_mul, A2, A1]
  simp only [Matrix.mul_assoc]


lemma sumlem {m N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) : (∑ j_1, if σ j_1 = j then if i = σ j_1 then (1 : ZMod m) else 0 else 0) = if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single (σ.symm j)]
  · by_cases h : i = j <;> simp [h]
  · intro b _ hb
    have : σ b ≠ j := fun h => hb (by rw [← h]; simp)
    simp [this]
  · simp

def permL {m N : ℕ} (σ : Equiv.Perm (Fin N)) : (Matrix (Fin N) (Fin N) (ZMod m))ˣ :=
  ⟨(1 : Matrix _ _ (ZMod m)).submatrix σ id, (1 : Matrix _ _ (ZMod m)).submatrix σ.symm id,
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.symm_apply_eq, Equiv.eq_symm_apply] <;> exact sumlem σ i j,
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.symm_apply_eq, Equiv.eq_symm_apply] <;> exact sumlem σ i j⟩

def permR {m N : ℕ} (σ : Equiv.Perm (Fin N)) : (Matrix (Fin N) (Fin N) (ZMod m))ˣ :=
  ⟨(1 : Matrix _ _ (ZMod m)).submatrix id σ, (1 : Matrix _ _ (ZMod m)).submatrix id σ.symm,
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.symm_apply_eq, Equiv.eq_symm_apply] <;> exact sumlem σ i j,
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.symm_apply_eq, Equiv.eq_symm_apply] <;> exact sumlem σ i j⟩

lemma permL_mul {m N : ℕ} (σ : Equiv.Perm (Fin N)) (A : Matrix (Fin N) (Fin N) (ZMod m)) :
    (permL (m := m) σ : Matrix (Fin N) (Fin N) (ZMod m)) * A = A.submatrix σ id := by
  ext i j; simp [permL, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply]

lemma mul_permR {m N : ℕ} (σ : Equiv.Perm (Fin N)) (A : Matrix (Fin N) (Fin N) (ZMod m)) :
    A * (permR (m := m) σ : Matrix (Fin N) (Fin N) (ZMod m)) = A.submatrix id σ := by
  ext i j; simp [permR, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply]

lemma core {m n : ℕ} [NeZero m]
    (hD : ∀ B : Matrix (Fin n) (Fin n) (ZMod m), Dg B) :
    ∀ v : ℕ, ∀ A : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m),
      (∃ i j, A i j ≠ 0 ∧ (A i j).val = v) → Dg A := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro A ⟨i0, j0, hne, hv⟩
    set A1 : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod m) :=
      ((permL (m := m) (Equiv.swap (0 : Fin (n+1)) i0) : Matrix _ _ (ZMod m)) * A *
        (permR (m := m) (Equiv.swap (0 : Fin (n+1)) j0) : Matrix _ _ (ZMod m))) with hA1
    have hA1e : ∀ i j, A1 i j = A (Equiv.swap 0 i0 i) (Equiv.swap 0 j0 j) := by
      intro i j; rw [hA1, permL_mul, mul_permR]; rfl
    have h00 : A1 0 0 = A i0 j0 := by rw [hA1e]; simp
    refine Dg_of A (permL (m := m) (Equiv.swap (0 : Fin (n+1)) i0)) (permR (m := m) (Equiv.swap (0 : Fin (n+1)) j0)) ?_
    show Dg A1
    refine piv hD A1 (by rw [h00]; exact hne) ?_
    intro A' ⟨i, j, h1, h2⟩
    rw [h00, hv] at h2
    exact ih _ h2 A' ⟨i, j, h1, rfl⟩

lemma all_dg {m : ℕ} [NeZero m] : ∀ N (A : Matrix (Fin N) (Fin N) (ZMod m)), Dg A := by
  intro N
  induction N with
  | zero =>
    intro A
    exact ⟨1, 1, 0, by ext i; exact i.elim0⟩
  | succ n ih =>
    intro A
    by_cases h : ∃ i j, A i j ≠ 0
    · obtain ⟨i, j, h⟩ := h
      exact core ih _ A ⟨i, j, h, rfl⟩
    · push Not at h
      refine ⟨1, 1, 0, ?_⟩
      ext i j
      simp [h i j]

end C1

theorem solution (n m : ℕ) (hm : 2 ≤ m) (A : Aird2026.Mnm n m) :
    ∃ (U V : Aird2026.GLnm n m) (d : Fin n → ZMod m),
      (U : Aird2026.Mnm n m) * A * (V : Aird2026.Mnm n m) = Matrix.diagonal d := by
  have : NeZero m := ⟨by omega⟩
  exact C1.all_dg n A
