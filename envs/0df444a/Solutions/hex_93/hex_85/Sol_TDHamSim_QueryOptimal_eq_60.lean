-- Prove2me | solution 1 for TDHamSim.QueryOptimal.eq_60
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:00:42.346808+00:00
-- url     : https://prove2.me/submissions/dc51c73c-412e-4411-9a6d-381465dc99cf

import Mathlib
import Definitions.hex_f7.hex_9d.Def_TDHamSim_QueryOptimal_LCU

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix.Norms.L2Operator
open TDHamSim.QueryOptimal

section split

variable (m : ℕ)

private lemma two_pow_succ' : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring

/-- `pub ⊕ (low half) ⊕ (high half)` with the low half grouped with `pub`. -/
private def splitLo : Sum Unit (Fin (2 ^ (m + 1))) ≃ Sum (Sum Unit (Fin (2 ^ m))) (Fin (2 ^ m)) where
  toFun
    | Sum.inl u => Sum.inl (Sum.inl u)
    | Sum.inr x => if h : x.val < 2 ^ m then Sum.inl (Sum.inr ⟨x.val, h⟩)
        else Sum.inr ⟨x.val - 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩
  invFun
    | Sum.inl (Sum.inl u) => Sum.inl u
    | Sum.inl (Sum.inr x) => Sum.inr ⟨x.val, by have := x.isLt; have := two_pow_succ' m; omega⟩
    | Sum.inr x => Sum.inr ⟨x.val + 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩
  left_inv := by
    intro a
    rcases a with u | x
    · rfl
    · by_cases h : x.val < 2 ^ m
      · simp [h]
      · simp only [h, dite_false]
        congr 1
        ext
        simp only
        omega
  right_inv := by
    intro b
    rcases b with (u | x) | x
    · rfl
    · simp [x.isLt]
    · simp only [dite_eq_ite]
      have : ¬ (x.val + 2 ^ m < 2 ^ m) := by omega
      simp [this]

/-- `pub ⊕ (high half) ⊕ (low half)` with the high half grouped with `pub`. -/
private def splitHi : Sum Unit (Fin (2 ^ (m + 1))) ≃ Sum (Sum Unit (Fin (2 ^ m))) (Fin (2 ^ m)) where
  toFun
    | Sum.inl u => Sum.inl (Sum.inl u)
    | Sum.inr x => if h : x.val < 2 ^ m then Sum.inr ⟨x.val, h⟩
        else Sum.inl (Sum.inr ⟨x.val - 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩)
  invFun
    | Sum.inl (Sum.inl u) => Sum.inl u
    | Sum.inl (Sum.inr x) => Sum.inr ⟨x.val + 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩
    | Sum.inr x => Sum.inr ⟨x.val, by have := x.isLt; have := two_pow_succ' m; omega⟩
  left_inv := by
    intro a
    rcases a with u | x
    · rfl
    · by_cases h : x.val < 2 ^ m
      · simp [h]
      · simp only [h, dite_false]
        congr 1
        ext
        simp only
        omega
  right_inv := by
    intro b
    rcases b with (u | x) | x
    · rfl
    · simp only [dite_eq_ite]
      have : ¬ (x.val + 2 ^ m < 2 ^ m) := by omega
      simp [this]
    · simp [x.isLt]

/-- Extend a matrix on `pub ⊕ (low half)` by the identity on the high half. -/
private noncomputable def ext0 (M : Mat (Sum Unit (Fin (2 ^ m)))) : Mat (Sum Unit (Fin (2 ^ (m + 1)))) :=
  Matrix.reindex (splitLo m).symm (splitLo m).symm (Matrix.fromBlocks M 0 0 1)

/-- Extend a matrix on `pub ⊕ (high half)` by the identity on the low half. -/
private noncomputable def ext1 (M : Mat (Sum Unit (Fin (2 ^ m)))) : Mat (Sum Unit (Fin (2 ^ (m + 1)))) :=
  Matrix.reindex (splitHi m).symm (splitHi m).symm (Matrix.fromBlocks M 0 0 1)

private lemma ext0_apply (M : Mat (Sum Unit (Fin (2 ^ m)))) (a b : Sum Unit (Fin (2 ^ (m + 1)))) :
    ext0 m M a b = Matrix.fromBlocks M 0 0 1 (splitLo m a) (splitLo m b) := by
  simp [ext0, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma ext1_apply (M : Mat (Sum Unit (Fin (2 ^ m)))) (a b : Sum Unit (Fin (2 ^ (m + 1)))) :
    ext1 m M a b = Matrix.fromBlocks M 0 0 1 (splitHi m a) (splitHi m b) := by
  simp [ext1, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma ext0_mul (M N : Mat (Sum Unit (Fin (2 ^ m)))) :
    ext0 m (M * N) = ext0 m M * ext0 m N := by
  unfold ext0
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

private lemma ext1_mul (M N : Mat (Sum Unit (Fin (2 ^ m)))) :
    ext1 m (M * N) = ext1 m M * ext1 m N := by
  unfold ext1
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

private lemma ext0_one : ext0 m (1 : Mat (Sum Unit (Fin (2 ^ m)))) = 1 := by
  unfold ext0
  rw [Matrix.fromBlocks_one]
  simp

private lemma ext1_one : ext1 m (1 : Mat (Sum Unit (Fin (2 ^ m)))) = 1 := by
  unfold ext1
  rw [Matrix.fromBlocks_one]
  simp

end split

section rot

variable (m : ℕ)

private def lo (j : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨j.val, by have := j.isLt; have := two_pow_succ' m; omega⟩

private def hi (j : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨j.val + 2 ^ m, by have := j.isLt; have := two_pow_succ' m; omega⟩

private lemma ext0_planeRot (j : Fin (2 ^ m)) (r : ℝ) :
    ext0 m (planeRot (2 ^ m) j r) = planeRot (2 ^ (m + 1)) (lo m j) r := by
  ext a b
  rw [ext0_apply]
  rcases a with u | x <;> rcases b with u' | y
  · simp [splitLo, planeRot]
  · by_cases hy : y.val < 2 ^ m
    · simp [splitLo, planeRot, hy, lo, Fin.ext_iff]
    · have hne : y ≠ lo m j := by
        intro h; apply hy; rw [h]; simp [lo]
      simp [splitLo, planeRot, hy, hne]
  · by_cases hx : x.val < 2 ^ m
    · simp [splitLo, planeRot, hx, lo, Fin.ext_iff]
    · have hne : x ≠ lo m j := by
        intro h; apply hx; rw [h]; simp [lo]
      simp [splitLo, planeRot, hx, hne]
  · by_cases hx : x.val < 2 ^ m <;> by_cases hy : y.val < 2 ^ m
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_true, Matrix.fromBlocks_apply₁₁, planeRot]
      simp [Fin.ext_iff, lo]
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_true, dite_false, Matrix.fromBlocks_apply₁₂,
        planeRot]
      have : x ≠ y := by intro h; rw [h] at hx; exact hy hx
      simp [this]
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_true, dite_false, Matrix.fromBlocks_apply₂₁,
        planeRot]
      have : x ≠ y := by intro h; rw [h] at hx; exact hx hy
      simp [this]
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_false, Matrix.fromBlocks_apply₂₂, planeRot]
      have hne : x ≠ lo m j := by
        intro h; apply hx; rw [h]; simp [lo]
      by_cases hxy : x = y
      · subst hxy; simp [hne]
      · have : (⟨x.val - 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩ : Fin (2 ^ m)) ≠
            ⟨y.val - 2 ^ m, by have := y.isLt; have := two_pow_succ' m; omega⟩ := by
          intro h
          apply hxy
          simp only [Fin.mk.injEq] at h
          ext; omega
        simp [hxy, Matrix.one_apply_ne this]


private lemma ext1_planeRot (j : Fin (2 ^ m)) (r : ℝ) :
    ext1 m (planeRot (2 ^ m) j r) = planeRot (2 ^ (m + 1)) (hi m j) r := by
  ext a b
  rw [ext1_apply]
  rcases a with u | x <;> rcases b with u' | y
  · simp [splitHi, planeRot]
  · by_cases hy : y.val < 2 ^ m
    · have hne : y ≠ hi m j := by
        intro h; rw [h] at hy; simp [hi] at hy
      simp [splitHi, planeRot, hy, hne]
    · have : (⟨y.val - 2 ^ m, by have := y.isLt; have := two_pow_succ' m; omega⟩ : Fin (2 ^ m)) = j
          ↔ y = hi m j := by
        constructor
        · intro h; ext; rw [← h]; simp [hi]; omega
        · intro h; subst h; ext; simp [hi]
      simp only [splitHi, Equiv.coe_fn_mk, hy, dite_false, Matrix.fromBlocks_apply₁₁, planeRot]
      by_cases h2 : y = hi m j
      · rw [if_pos (this.2 h2), if_pos h2]
      · rw [if_neg (fun h => h2 (this.1 h)), if_neg h2]
  · by_cases hx : x.val < 2 ^ m
    · have hne : x ≠ hi m j := by
        intro h; rw [h] at hx; simp [hi] at hx
      simp [splitHi, planeRot, hx, hne]
    · have : (⟨x.val - 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩ : Fin (2 ^ m)) = j
          ↔ x = hi m j := by
        constructor
        · intro h; ext; rw [← h]; simp [hi]; omega
        · intro h; subst h; ext; simp [hi]
      simp only [splitHi, Equiv.coe_fn_mk, hx, dite_false, Matrix.fromBlocks_apply₁₁, planeRot]
      by_cases h2 : x = hi m j
      · rw [if_pos (this.2 h2), if_pos h2]
      · rw [if_neg (fun h => h2 (this.1 h)), if_neg h2]
  · by_cases hx : x.val < 2 ^ m <;> by_cases hy : y.val < 2 ^ m
    · simp only [splitHi, Equiv.coe_fn_mk, hx, hy, dite_true, Matrix.fromBlocks_apply₂₂, planeRot]
      have hne : x ≠ hi m j := by
        intro h; rw [h] at hx; simp [hi] at hx
      by_cases hxy : x = y
      · subst hxy; simp [hne]
      · have : (⟨x.val, hx⟩ : Fin (2 ^ m)) ≠ ⟨y.val, hy⟩ := by
          intro h; apply hxy; simp only [Fin.mk.injEq] at h; ext; exact h
        simp [hxy, Matrix.one_apply_ne this]
    · simp only [splitHi, Equiv.coe_fn_mk, hx, hy, dite_true, dite_false, Matrix.fromBlocks_apply₂₁,
        planeRot]
      have : x ≠ y := by intro h; rw [h] at hx; exact hy hx
      simp [this]
    · simp only [splitHi, Equiv.coe_fn_mk, hx, hy, dite_true, dite_false, Matrix.fromBlocks_apply₁₂,
        planeRot]
      have : x ≠ y := by intro h; rw [h] at hx; exact hx hy
      simp [this]
    · simp only [splitHi, Equiv.coe_fn_mk, hx, hy, dite_false, Matrix.fromBlocks_apply₁₁, planeRot]
      have e1 : ∀ z : Fin (2 ^ (m + 1)), ¬ z.val < 2 ^ m →
          ((⟨z.val - 2 ^ m, by have := z.isLt; have := two_pow_succ' m; omega⟩ : Fin (2 ^ m)) = j
            ↔ z = hi m j) := by
        intro z hz
        constructor
        · intro h; ext; rw [← h]; simp [hi]; omega
        · intro h; subst h; ext; simp [hi]
      have e2 : ((⟨x.val - 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩ : Fin (2 ^ m)) =
          ⟨y.val - 2 ^ m, by have := y.isLt; have := two_pow_succ' m; omega⟩) ↔ x = y := by
        constructor
        · intro h; simp only [Fin.mk.injEq] at h; ext; omega
        · intro h; subst h; rfl
      by_cases hxy : x = y
      · subst hxy
        simp only [if_true]
        by_cases h2 : x = hi m j
        · rw [if_pos ((e1 x hx).2 h2), if_pos h2]
        · rw [if_neg (fun h => h2 ((e1 x hx).1 h)), if_neg h2]
      · rw [if_neg (fun h => hxy (e2.1 h)), if_neg hxy]

end rot

section prod

private lemma fold_map {α β : Type*} [Monoid α] [Monoid β] (φ : α → β) (h1 : φ 1 = 1)
    (hm : ∀ a b, φ (a * b) = φ a * φ b) (L : List α) (X : α) :
    (L.map φ).foldl (fun acc U => U * acc) (φ X) = φ (L.foldl (fun acc U => U * acc) X) := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← hm, ih]

private lemma fold_init {α : Type*} [Monoid α] (L : List α) (X : α) :
    L.foldl (fun acc U => U * acc) X = L.foldl (fun acc U => U * acc) 1 * X := by
  induction L generalizing X with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (a * 1), mul_one, mul_assoc]

variable (m : ℕ)

private lemma ofFn_split {α : Type*} (f : Fin (2 ^ (m + 1)) → α) :
    List.ofFn f = List.ofFn (fun i : Fin (2 ^ m) => f (lo m i)) ++
      List.ofFn (fun i : Fin (2 ^ m) => f (hi m i)) := by
  rw [List.ofFn_congr (two_pow_succ' m), List.ofFn_add]
  congr 1 <;> (try congr 1) <;> funext i <;> congr 1 <;> ext <;>
    simp only [lo, hi, Fin.val_mk, Fin.coe_cast, Fin.coe_natAdd, Fin.coe_castAdd,
      Fin.coe_castLE] <;> omega

private lemma ofFn_map' {α β : Type*} {n : ℕ} (f : Fin n → α) (g : α → β) :
    List.ofFn (fun i => g (f i)) = (List.ofFn f).map g := by
  rw [List.map_ofFn]
  rfl

private lemma rotationProduct_succ (c : ℝ) :
    rotationProduct (2 ^ (m + 1)) c =
      ext1 m (rotationProduct (2 ^ m) c) * ext0 m (rotationProduct (2 ^ m) c) := by
  unfold rotationProduct
  rw [ofFn_split, List.foldl_append, fold_init]
  simp_rw [← ext0_planeRot, ← ext1_planeRot]
  rw [ofFn_map' (fun i => planeRot (2 ^ m) i c) (ext0 m),
    ofFn_map' (fun i => planeRot (2 ^ m) i c) (ext1 m)]
  have k0 := fold_map (ext0 m) (ext0_one m) (ext0_mul m)
    (List.ofFn fun i => planeRot (2 ^ m) i c) 1
  have k1 := fold_map (ext1 m) (ext1_one m) (ext1_mul m)
    (List.ofFn fun i => planeRot (2 ^ m) i c) 1
  rw [ext0_one] at k0
  rw [ext1_one] at k1
  rw [k0, k1]

end prod

section comm

variable (m : ℕ)

private lemma ext0_fb (W : Mat (Fin (2 ^ m))) :
    ext0 m (Matrix.fromBlocks 1 0 0 W) =
      Matrix.reindex (splitHi m).symm (splitHi m).symm (Matrix.fromBlocks 1 0 0 W) := by
  ext a b
  rw [ext0_apply]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rcases a with u | x <;> rcases b with u' | y
  · simp [splitLo, splitHi]
  · by_cases hy : y.val < 2 ^ m <;> simp [splitLo, splitHi, hy]
  · by_cases hx : x.val < 2 ^ m <;> simp [splitLo, splitHi, hx]
  · by_cases hx : x.val < 2 ^ m <;> by_cases hy : y.val < 2 ^ m
    · simp [splitLo, splitHi, hx, hy]
    · simp [splitLo, splitHi, hx, hy]
    · simp [splitLo, splitHi, hx, hy]
    · simp only [splitLo, splitHi, Equiv.coe_fn_mk, hx, hy, dite_false, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₁₁]
      by_cases hxy : x = y
      · subst hxy; simp
      · have h1 : (⟨x.val - 2 ^ m, by have := x.isLt; have := two_pow_succ' m; omega⟩ : Fin (2 ^ m)) ≠
            ⟨y.val - 2 ^ m, by have := y.isLt; have := two_pow_succ' m; omega⟩ := by
          intro h; apply hxy; simp only [Fin.mk.injEq] at h; ext; omega
        rw [Matrix.one_apply_ne h1, Matrix.one_apply_ne (by simpa using h1)]

private lemma ext1_fb (W : Mat (Fin (2 ^ m))) :
    ext1 m (Matrix.fromBlocks 1 0 0 W) =
      Matrix.reindex (splitLo m).symm (splitLo m).symm (Matrix.fromBlocks 1 0 0 W) := by
  ext a b
  rw [ext1_apply]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rcases a with u | x <;> rcases b with u' | y
  · simp [splitLo, splitHi]
  · by_cases hy : y.val < 2 ^ m <;> simp [splitLo, splitHi, hy]
  · by_cases hx : x.val < 2 ^ m <;> simp [splitLo, splitHi, hx]
  · by_cases hx : x.val < 2 ^ m <;> by_cases hy : y.val < 2 ^ m
    · simp only [splitLo, splitHi, Equiv.coe_fn_mk, hx, hy, dite_true, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₁₁]
      by_cases hxy : x = y
      · subst hxy; simp
      · have h1 : (⟨x.val, hx⟩ : Fin (2 ^ m)) ≠ ⟨y.val, hy⟩ := by
          intro h; apply hxy; simp only [Fin.mk.injEq] at h; ext; exact h
        rw [Matrix.one_apply_ne h1, Matrix.one_apply_ne (by simpa using h1)]
    · simp [splitLo, splitHi, hx, hy]
    · simp [splitLo, splitHi, hx, hy]
    · simp [splitLo, splitHi, hx, hy]

private lemma comm01 (W : Mat (Fin (2 ^ m))) (Y : Mat (Sum Unit (Fin (2 ^ m)))) :
    ext0 m (Matrix.fromBlocks 1 0 0 W) * ext1 m Y = ext1 m Y * ext0 m (Matrix.fromBlocks 1 0 0 W) := by
  rw [ext0_fb]
  unfold ext1
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

private lemma comm10 (W : Mat (Fin (2 ^ m))) (Y : Mat (Sum Unit (Fin (2 ^ m)))) :
    ext1 m (Matrix.fromBlocks 1 0 0 W) * ext0 m Y = ext0 m Y * ext1 m (Matrix.fromBlocks 1 0 0 W) := by
  rw [ext1_fb]
  unfold ext0
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

end comm

section level

variable (m : ℕ)

private lemma nat_high (ℓ : ℕ) (hℓ : ℓ < m) (x : ℕ) :
    (x + 2 ^ m) / 2 ^ (ℓ + 1) = x / 2 ^ (ℓ + 1) + 2 ^ m / 2 ^ (ℓ + 1) ∧
    (x + 2 ^ m) % 2 ^ ℓ = x % 2 ^ ℓ ∧
    (x + 2 ^ m).testBit ℓ = x.testBit ℓ := by
  have hd1 : 2 ^ (ℓ + 1) ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
  have hd0 : 2 ^ ℓ ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
  refine ⟨Nat.add_div_of_dvd_left hd1, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd0, add_zero, Nat.mod_mod]
  · rw [add_comm]
    exact Nat.testBit_two_pow_add_gt hℓ x

private lemma nat_mixed (ℓ : ℕ) (hℓ : ℓ < m) (x y : ℕ) (hx : x < 2 ^ m) (hy : 2 ^ m ≤ y) :
    x / 2 ^ (ℓ + 1) ≠ y / 2 ^ (ℓ + 1) := by
  have hd1 : 2 ^ (ℓ + 1) ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
  have h1 := Nat.div_lt_div_of_lt_of_dvd hd1 hx
  have h2 := Nat.div_le_div_right (c := 2 ^ (ℓ + 1)) hy
  omega


private lemma fb_timeMix (ℓ : ℕ) (hℓ : ℓ < m) (M : Mat Bool) :
    (Matrix.fromBlocks 1 0 0 (timeMix (m + 1) ℓ M) : Mat (Sum Unit (Fin (2 ^ (m + 1))))) =
      ext0 m (Matrix.fromBlocks 1 0 0 (timeMix m ℓ M)) *
        ext1 m (Matrix.fromBlocks 1 0 0 (timeMix m ℓ M)) := by
  rw [ext1_fb]
  unfold ext0
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
  ext a b
  simp only [Matrix.submatrix_apply]
  rcases a with u | x <;> rcases b with u' | y
  · simp [splitLo]
  · by_cases hy : y.val < 2 ^ m <;> simp [splitLo, hy]
  · by_cases hx : x.val < 2 ^ m <;> simp [splitLo, hx]
  · simp only [Matrix.fromBlocks_apply₂₂]
    by_cases hx : x.val < 2 ^ m <;> by_cases hy : y.val < 2 ^ m
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_true, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂]
      simp only [timeMix, Fin.ext_iff]
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_true, dite_false, Matrix.fromBlocks_apply₁₂]
      have h1 := nat_mixed m ℓ hℓ x.val y.val hx (by omega)
      have h2 : x ≠ y := by intro h; rw [h] at hx; exact hy hx
      simp only [timeMix, h1, false_and, if_false, h2, Matrix.zero_apply]
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_true, dite_false, Matrix.fromBlocks_apply₂₁]
      have h1 := nat_mixed m ℓ hℓ y.val x.val hy (by omega)
      have h2 : x ≠ y := by intro h; rw [h] at hx; exact hx hy
      simp only [timeMix, Ne.symm h1, false_and, if_false, h2, Matrix.zero_apply]
    · simp only [splitLo, Equiv.coe_fn_mk, hx, hy, dite_false, Matrix.fromBlocks_apply₂₂]
      obtain ⟨x', hx'⟩ : ∃ x', x.val = x' + 2 ^ m := ⟨x.val - 2 ^ m, by omega⟩
      obtain ⟨y', hy'⟩ : ∃ y', y.val = y' + 2 ^ m := ⟨y.val - 2 ^ m, by omega⟩
      have ex := nat_high m ℓ hℓ x'
      have ey := nat_high m ℓ hℓ y'
      simp only [timeMix, hx', hy', ex.1, ey.1, ex.2.1, ey.2.1, ex.2.2, ey.2.2, Nat.add_sub_cancel,
        add_left_inj, Fin.ext_iff]

end level

section lifted

variable (m : ℕ)

private noncomputable def fb {k : ℕ} (W : Mat (Fin k)) : Mat (Sum Unit (Fin k)) :=
  Matrix.fromBlocks 1 0 0 W

private lemma fb_mul {k : ℕ} (A B : Mat (Fin k)) : fb (A * B) = fb A * fb B := by
  simp [fb, Matrix.fromBlocks_multiply]

private lemma fb_one {k : ℕ} : fb (1 : Mat (Fin k)) = 1 := by
  simp [fb, Matrix.fromBlocks_one]

private lemma pair_fold (L : List (Mat (Fin (2 ^ m)))) (X : Mat (Fin (2 ^ m))) :
    (L.map (fun W => ext0 m (fb W) * ext1 m (fb W))).foldl (fun acc U => U * acc)
      (ext0 m (fb X) * ext1 m (fb X)) =
    ext0 m (fb (L.foldl (fun acc U => U * acc) X)) * ext1 m (fb (L.foldl (fun acc U => U * acc) X)) := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : ext0 m (fb a) * ext1 m (fb a) * (ext0 m (fb X) * ext1 m (fb X)) =
        ext0 m (fb (a * X)) * ext1 m (fb (a * X)) := by
      rw [fb_mul, ext0_mul, ext1_mul]
      calc ext0 m (fb a) * ext1 m (fb a) * (ext0 m (fb X) * ext1 m (fb X))
          = ext0 m (fb a) * (ext1 m (fb a) * ext0 m (fb X)) * ext1 m (fb X) := by
            simp only [mul_assoc]
        _ = ext0 m (fb a) * (ext0 m (fb X) * ext1 m (fb a)) * ext1 m (fb X) := by
            rw [show ext1 m (fb a) * ext0 m (fb X) = ext0 m (fb X) * ext1 m (fb a) from comm10 m a _]
        _ = _ := by simp only [mul_assoc]
    rw [this, ih]

private lemma liftedW_succ (out : Bool) (c : ℝ) :
    liftedW (m + 1) out c = ext0 m (liftedW m out c) * ext1 m (liftedW m out c) *
      fb (timeMix (m + 1) m (mix out (c ^ (2 ^ m)))) := by
  have hL : liftedW (m + 1) out c = fb (timeW (m + 1) out c) := rfl
  have hL' : liftedW m out c = fb (timeW m out c) := rfl
  rw [hL, hL']
  unfold timeW
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.foldl_cons, mul_one, fold_init, fb_mul]
  congr 1
  -- the lower levels
  have hmap : ((List.range m).reverse.map fun ℓ => fb (timeMix (m + 1) ℓ (mix out (c ^ 2 ^ ℓ)))) =
      ((List.range m).reverse.map fun ℓ => timeMix m ℓ (mix out (c ^ 2 ^ ℓ))).map
        (fun W => ext0 m (fb W) * ext1 m (fb W)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro ℓ hℓ
    rw [List.mem_reverse, List.mem_range] at hℓ
    exact fb_timeMix m ℓ hℓ _
  have hfold := fold_map (fb (k := 2 ^ (m + 1))) fb_one fb_mul
    ((List.range m).reverse.map fun ℓ => timeMix (m + 1) ℓ (mix out (c ^ 2 ^ ℓ))) 1
  rw [fb_one, List.map_map] at hfold
  rw [← hfold]
  simp only [Function.comp_def]
  rw [hmap]
  have hp := pair_fold m ((List.range m).reverse.map fun ℓ => timeMix m ℓ (mix out (c ^ 2 ^ ℓ))) 1
  rw [fb_one, ext0_one, ext1_one, one_mul] at hp
  exact hp

end lifted

section top

variable (m : ℕ)

private lemma lt_succ_pow : 2 ^ m < 2 ^ (m + 1) := by
  have := two_pow_succ' m; have : 0 < 2 ^ m := by positivity
  omega

private def i0 : Fin (2 ^ (m + 1)) := ⟨0, by positivity⟩
private def iL : Fin (2 ^ (m + 1)) := ⟨2 ^ m, lt_succ_pow m⟩

private abbrev R3 := {x : Fin (2 ^ (m + 1)) // x.val ≠ 0 ∧ x.val ≠ 2 ^ m}

private def e3 : Sum Unit (Fin (2 ^ (m + 1))) ≃ Sum (Fin 3) (R3 m) where
  toFun
    | Sum.inl _ => Sum.inl 0
    | Sum.inr x => if h0 : x.val = 0 then Sum.inl 1 else
        if hL : x.val = 2 ^ m then Sum.inl 2 else Sum.inr ⟨x, h0, hL⟩
  invFun
    | Sum.inl i => if i = 0 then Sum.inl () else if i = 1 then Sum.inr (i0 m) else Sum.inr (iL m)
    | Sum.inr x => Sum.inr x.1
  left_inv := by
    intro a
    rcases a with u | x
    · rfl
    · by_cases h0 : x.val = 0
      · have : x = i0 m := Fin.ext (by simp [i0, h0])
        subst this
        simp [i0]
      · by_cases hL : x.val = 2 ^ m
        · have : x = iL m := Fin.ext (by simp [iL, hL])
          subst this
          have h1 : (2 ^ m : ℕ) ≠ 0 := by positivity
          simp [iL, h1]
        · simp [h0, hL]
  right_inv := by
    intro b
    rcases b with i | x
    · fin_cases i
      · rfl
      · simp [i0]
      · have h1 : (2 ^ m : ℕ) ≠ 0 := by positivity
        simp [iL, h1]
    · obtain ⟨x, h0, hL⟩ := x
      simp [h0, hL]

private def IsIdOut (A : Mat (Sum Unit (Fin (2 ^ (m + 1))))) : Prop :=
  ∀ a b, ((∃ x, e3 m a = Sum.inr x) ∨ (∃ y, e3 m b = Sum.inr y)) → A a b = if a = b then 1 else 0

private noncomputable def r3 (A : Mat (Sum Unit (Fin (2 ^ (m + 1))))) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => A ((e3 m).symm (Sum.inl i)) ((e3 m).symm (Sum.inl j))

private lemma reindex_r3 (A : Mat (Sum Unit (Fin (2 ^ (m + 1))))) (hA : IsIdOut m A) :
    A = Matrix.reindex (e3 m).symm (e3 m).symm (Matrix.fromBlocks (r3 m A) 0 0 1) := by
  ext a b
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rcases ha : e3 m a with i | x <;> rcases hb : e3 m b with j | y
  · simp only [Matrix.fromBlocks_apply₁₁, r3]
    rw [← ha, ← hb]
    simp
  · rw [Matrix.fromBlocks_apply₁₂, hA a b (Or.inr ⟨y, hb⟩)]
    have : a ≠ b := by
      intro h; rw [h] at ha; rw [ha] at hb; cases hb
    simp [this]
  · rw [Matrix.fromBlocks_apply₂₁, hA a b (Or.inl ⟨x, ha⟩)]
    have : a ≠ b := by
      intro h; rw [h] at ha; rw [ha] at hb; cases hb
    simp [this]
  · rw [Matrix.fromBlocks_apply₂₂, hA a b (Or.inl ⟨x, ha⟩)]
    by_cases hab : a = b
    · subst hab; rw [ha] at hb; cases hb; simp
    · have : x ≠ y := by
        intro h; apply hab
        have := (e3 m).injective (ha.trans (h ▸ hb.symm))
        exact this
      simp [hab, Matrix.one_apply_ne this]

private lemma reindex_mul3 (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.reindex (e3 m).symm (e3 m).symm (Matrix.fromBlocks X 0 0 (1 : Mat (R3 m))) *
      Matrix.reindex (e3 m).symm (e3 m).symm (Matrix.fromBlocks Y 0 0 (1 : Mat (R3 m))) =
    Matrix.reindex (e3 m).symm (e3 m).symm (Matrix.fromBlocks (X * Y) 0 0 (1 : Mat (R3 m))) := by
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

private lemma reindex_ct3 (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (Matrix.reindex (e3 m).symm (e3 m).symm (Matrix.fromBlocks X 0 0 (1 : Mat (R3 m)))).conjTranspose =
    Matrix.reindex (e3 m).symm (e3 m).symm (Matrix.fromBlocks X.conjTranspose 0 0 (1 : Mat (R3 m))) := by
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
  simp

end top

section top2

variable (m : ℕ)

private lemma e3_inr_iff (x : Fin (2 ^ (m + 1))) :
    (∃ z, e3 m (Sum.inr x) = Sum.inr z) ↔ (x.val ≠ 0 ∧ x.val ≠ 2 ^ m) := by
  constructor
  · rintro ⟨z, hz⟩
    simp only [e3, Equiv.coe_fn_mk] at hz
    by_cases h0 : x.val = 0
    · simp [h0] at hz
    · by_cases hL : x.val = 2 ^ m
      · simp [h0, hL] at hz
      · exact ⟨h0, hL⟩
  · rintro ⟨h0, hL⟩
    refine ⟨⟨x, h0, hL⟩, ?_⟩
    unfold e3
    simp only [Equiv.coe_fn_mk]
    rw [dif_neg h0, dif_neg hL]

private lemma e3_inl (u : Unit) : ¬ ∃ z, e3 m (Sum.inl u) = Sum.inr z := by
  rintro ⟨z, hz⟩
  simp [e3] at hz

private lemma planeRot_idOut (j : Fin (2 ^ (m + 1))) (hj : j.val = 0 ∨ j.val = 2 ^ m) (r : ℝ) :
    IsIdOut m (planeRot (2 ^ (m + 1)) j r) := by
  intro a b h
  rcases a with u | x <;> rcases b with u' | y
  · rcases h with ⟨z, hz⟩ | ⟨z, hz⟩ <;> simp [e3] at hz
  · rcases h with h | h
    · exact absurd h (e3_inl m u)
    · rw [e3_inr_iff] at h
      have : y ≠ j := by intro h'; subst h'; omega
      simp [planeRot, this]
  · rcases h with h | h
    · rw [e3_inr_iff] at h
      have : x ≠ j := by intro h'; subst h'; omega
      simp [planeRot, this]
    · exact absurd h (e3_inl m u')
  · rcases h with h | h
    · rw [e3_inr_iff] at h
      have : x ≠ j := by intro h'; subst h'; omega
      by_cases hxy : x = y
      · subst hxy; simp [planeRot, this]
      · simp [planeRot, hxy]
    · rw [e3_inr_iff] at h
      have : y ≠ j := by intro h'; subst h'; omega
      by_cases hxy : x = y
      · subst hxy; simp [planeRot, this]
      · simp [planeRot, hxy]

private lemma mod_ne (x : Fin (2 ^ (m + 1))) (h0 : x.val ≠ 0) (hL : x.val ≠ 2 ^ m) :
    x.val % 2 ^ m ≠ 0 := by
  intro h
  have hx := x.isLt
  have := two_pow_succ' m
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  have hk2 : k < 2 := by
    by_contra hc
    push Not at hc
    have : 2 ^ m * 2 ≤ 2 ^ m * k := Nat.mul_le_mul_left _ hc
    omega
  interval_cases k <;> omega

private lemma top_idOut (M : Mat Bool) :
    IsIdOut m (fb (timeMix (m + 1) m M)) := by
  intro a b h
  rcases a with u | x <;> rcases b with u' | y
  · rcases h with ⟨z, hz⟩ | ⟨z, hz⟩ <;> simp [e3] at hz
  · simp [fb]
  · simp [fb]
  · simp only [fb, Matrix.fromBlocks_apply₂₂, timeMix]
    rcases h with h | h
    · rw [e3_inr_iff] at h
      have := mod_ne m x h.1 h.2
      simp only [this, false_and, and_false, if_false]
      simp [Sum.inr.injEq]
    · rw [e3_inr_iff] at h
      have := mod_ne m y h.1 h.2
      simp only [this, false_and, and_false, if_false]
      simp [Sum.inr.injEq]

end top2

section top3

variable (m : ℕ)

private lemma e3s0 : (e3 m).symm (Sum.inl 0) = Sum.inl () := rfl
private lemma e3s1 : (e3 m).symm (Sum.inl 1) = Sum.inr (i0 m) := by simp [e3]
private lemma e3s2 : (e3 m).symm (Sum.inl 2) = Sum.inr (iL m) := by simp [e3]

private lemma i0_ne_iL : i0 m ≠ iL m := by
  intro h
  have := congrArg Fin.val h
  simp [i0, iL] at this
  exact absurd this.symm (by positivity)

private lemma r3_planeRot0 (r : ℝ) :
    r3 m (planeRot (2 ^ (m + 1)) (i0 m) r) =
      !![(r : ℂ), -((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ), 0;
        ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ), (r : ℂ), 0; 0, 0, 1] := by
  have hne := i0_ne_iL m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r3, e3s0, e3s1, e3s2, planeRot, hne, Ne.symm hne]

private lemma r3_planeRotL (r : ℝ) :
    r3 m (planeRot (2 ^ (m + 1)) (iL m) r) =
      !![(r : ℂ), 0, -((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ);
        0, 1, 0; ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ), 0, (r : ℂ)] := by
  have hne := i0_ne_iL m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r3, e3s0, e3s1, e3s2, planeRot, hne, Ne.symm hne]

private lemma r3_top (M : Mat Bool) :
    r3 m (fb (timeMix (m + 1) m M)) =
      !![1, 0, 0; 0, M false false, M false true; 0, M true false, M true true] := by
  have hne := i0_ne_iL m
  have hlt := lt_succ_pow m
  have hd : 2 ^ m / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt hlt
  have hb : (2 ^ m).testBit m = true := Nat.testBit_two_pow_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r3, e3s0, e3s1, e3s2, fb, timeMix, i0, iL, hd, hb]

end top3

section mat3

private lemma mat3_id (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (!![1, 0, 0; 0, mix true r false false, mix true r false true;
        0, mix true r true false, mix true r true true] : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose *
      !![(r : ℂ), 0, -((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ);
        0, 1, 0; ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ), 0, (r : ℂ)] *
      !![(r : ℂ), -((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ), 0;
        ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ), (r : ℂ), 0; 0, 0, 1] *
      !![1, 0, 0; 0, mix false r false false, mix false r false true;
        0, mix false r true false, mix false r true true] =
    !![((r ^ 2 : ℝ) : ℂ), -((Real.sqrt (1 - (r ^ 2) ^ 2) : ℝ) : ℂ), 0;
        ((Real.sqrt (1 - (r ^ 2) ^ 2) : ℝ) : ℂ), ((r ^ 2 : ℝ) : ℂ), 0; 0, 0, 1] := by
  have hs : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have ht : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have h4 : Real.sqrt (1 - (r ^ 2) ^ 2) = Real.sqrt (1 - r ^ 2) * Real.sqrt (1 + r ^ 2) := by
    rw [← Real.sqrt_mul (by nlinarith)]
    congr 1
    ring
  have hs0 : Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
  set s := Real.sqrt (1 + r ^ 2) with hsdef
  set t := Real.sqrt (1 - r ^ 2) with htdef
  have hsC : (s : ℂ) ^ 2 = 1 + (r : ℂ) ^ 2 := by exact_mod_cast hs
  have htC : (t : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by exact_mod_cast ht
  have hsC0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  rw [h4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mix, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, ← hsdef, ← htdef] <;>
    field_simp <;>
    (try ring_nf) <;> (try simp only [hsC, htC]) <;> (try ring_nf) <;>
    (try simp only [hsC, htC]) <;> (try ring_nf) <;> done

end mat3

section topid

variable (m : ℕ)

private lemma top_identity (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (fb (timeMix (m + 1) m (mix true r))).conjTranspose * planeRot (2 ^ (m + 1)) (iL m) r *
        planeRot (2 ^ (m + 1)) (i0 m) r * fb (timeMix (m + 1) m (mix false r)) =
      planeRot (2 ^ (m + 1)) (i0 m) (r ^ 2) := by
  rw [reindex_r3 m (fb (timeMix (m + 1) m (mix true r))) (top_idOut m _),
    reindex_r3 m (planeRot (2 ^ (m + 1)) (iL m) r) (planeRot_idOut m _ (Or.inr rfl) r),
    reindex_r3 m (planeRot (2 ^ (m + 1)) (i0 m) r) (planeRot_idOut m _ (Or.inl rfl) r),
    reindex_r3 m (fb (timeMix (m + 1) m (mix false r))) (top_idOut m _),
    reindex_r3 m (planeRot (2 ^ (m + 1)) (i0 m) (r ^ 2)) (planeRot_idOut m _ (Or.inl rfl) _)]
  rw [reindex_ct3, reindex_mul3, reindex_mul3, reindex_mul3]
  rw [r3_top, r3_top, r3_planeRot0, r3_planeRotL, r3_planeRot0]
  rw [mat3_id r hr0 hr1]

end topid

section ct

variable (m : ℕ)

private lemma ext0_ct (M : Mat (Sum Unit (Fin (2 ^ m)))) :
    ext0 m M.conjTranspose = (ext0 m M).conjTranspose := by
  unfold ext0
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
  simp

private lemma ext1_ct (M : Mat (Sum Unit (Fin (2 ^ m)))) :
    ext1 m M.conjTranspose = (ext1 m M).conjTranspose := by
  unfold ext1
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
  simp

private lemma fb_ct {k : ℕ} (W : Mat (Fin k)) : (fb W).conjTranspose = fb W.conjTranspose := by
  simp [fb, Matrix.fromBlocks_conjTranspose]

end ct

section main

private lemma liftedW_fb (m : ℕ) (out : Bool) (c : ℝ) : liftedW m out c = fb (timeW m out c) := rfl

private lemma dyadic_main (c : ℝ) (hc : 0 < c) (hc1 : c < 1) : ∀ m : ℕ,
    (liftedW m true c).conjTranspose * rotationProduct (2 ^ m) c * liftedW m false c =
      planeRot (2 ^ m) ⟨0, pow_pos (by decide) _⟩ (c ^ (2 ^ m)) := by
  intro m
  induction m with
  | zero =>
    have h1 : ∀ out, liftedW 0 out c = 1 := by
      intro out
      rw [liftedW_fb]
      unfold timeW
      simp [fb_one]
    rw [h1, h1]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, rotationProduct]
    simp
  | succ m ih =>
    set r := c ^ (2 ^ m) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := pow_lt_one₀ hc.le hc1 (by positivity)
    rw [liftedW_succ m true c, liftedW_succ m false c, rotationProduct_succ m c]
    rw [← hr]
    set Wt := liftedW m true c with hWt
    set Wf := liftedW m false c with hWf
    set R := rotationProduct (2 ^ m) c with hR
    set To := fb (timeMix (m + 1) m (mix true r)) with hTo
    set Ti := fb (timeMix (m + 1) m (mix false r)) with hTi
    have hWt' : Wt.conjTranspose = fb (timeW m true c).conjTranspose := by
      rw [hWt, liftedW_fb, fb_ct]
    have hWf' : Wf = fb (timeW m false c) := by rw [hWf, liftedW_fb]
    -- conjugate transpose of the product
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← ext0_ct, ← ext1_ct, hWt']
    -- commute the low part of `W^out` past the high rotations
    have c1 : ext0 m (fb (timeW m true c).conjTranspose) * ext1 m R =
        ext1 m R * ext0 m (fb (timeW m true c).conjTranspose) := comm01 m _ R
    have c2 : ext0 m (Wt.conjTranspose * R * Wf) * ext1 m (fb (timeW m false c)) =
        ext1 m (fb (timeW m false c)) * ext0 m (Wt.conjTranspose * R * Wf) :=
      (comm10 m _ _).symm
    have ih' : Wt.conjTranspose * R * Wf = planeRot (2 ^ m) ⟨0, pow_pos (by decide) _⟩ r := ih
    calc To.conjTranspose * (ext1 m (fb (timeW m true c).conjTranspose) *
          ext0 m (fb (timeW m true c).conjTranspose)) * (ext1 m R * ext0 m R) *
          (ext0 m Wf * ext1 m Wf * Ti)
        = To.conjTranspose * ext1 m (fb (timeW m true c).conjTranspose) *
            (ext0 m (fb (timeW m true c).conjTranspose) * ext1 m R) * ext0 m R *
            ext0 m Wf * ext1 m Wf * Ti := by simp only [Matrix.mul_assoc]
      _ = To.conjTranspose * ext1 m (fb (timeW m true c).conjTranspose) *
            ext1 m R * (ext0 m (fb (timeW m true c).conjTranspose) * ext0 m R * ext0 m Wf) *
            ext1 m Wf * Ti := by rw [c1]; simp only [Matrix.mul_assoc]
      _ = To.conjTranspose * ext1 m (fb (timeW m true c).conjTranspose) *
            ext1 m R * ext0 m (Wt.conjTranspose * R * Wf) * ext1 m (fb (timeW m false c)) * Ti := by
          rw [← ext0_mul, ← ext0_mul, ← hWt', ← hWf']
      _ = To.conjTranspose * (ext1 m (fb (timeW m true c).conjTranspose) * ext1 m R *
            ext1 m (fb (timeW m false c))) * ext0 m (Wt.conjTranspose * R * Wf) * Ti := by
          rw [Matrix.mul_assoc (To.conjTranspose * ext1 m (fb (timeW m true c).conjTranspose) *
            ext1 m R), c2]
          simp only [Matrix.mul_assoc]
      _ = To.conjTranspose * ext1 m (Wt.conjTranspose * R * Wf) *
            ext0 m (Wt.conjTranspose * R * Wf) * Ti := by
          rw [← ext1_mul, ← ext1_mul, ← hWt', ← hWf']
      _ = To.conjTranspose * planeRot (2 ^ (m + 1)) (iL m) r * planeRot (2 ^ (m + 1)) (i0 m) r * Ti := by
          rw [ih', ext1_planeRot, ext0_planeRot]
          have e1 : hi m ⟨0, pow_pos (by decide) _⟩ = iL m := by ext; simp [hi, iL]
          have e2 : lo m ⟨0, pow_pos (by decide) _⟩ = i0 m := by ext; simp [lo, i0]
          rw [e1, e2]
      _ = planeRot (2 ^ (m + 1)) (i0 m) (r ^ 2) := top_identity m r hr0 hr1
      _ = planeRot (2 ^ (m + 1)) ⟨0, pow_pos (by decide) _⟩ (c ^ 2 ^ (m + 1)) := by
          rw [hr, ← pow_mul, ← pow_succ]
          rfl

end main


section liftS

variable (J a n : ℕ)

private abbrev Zb : Bits a := fun _ => false

private abbrev Rest := {p : Priv J a n // p.2.1 ≠ Zb a}

private def kap : Space J a n ≃ Sum (Sum Unit (Fin J) × Bits n) (Rest J a n) where
  toFun
    | Sum.inl s => Sum.inl (Sum.inl (), s)
    | Sum.inr p => if h : p.2.1 = Zb a then Sum.inl (Sum.inr p.1, p.2.2) else Sum.inr ⟨p, h⟩
  invFun
    | Sum.inl (Sum.inl _, s) => Sum.inl s
    | Sum.inl (Sum.inr t, s) => Sum.inr (t, (Zb a, s))
    | Sum.inr q => Sum.inr q.1
  left_inv := by
    intro x
    rcases x with s | ⟨t, u, s⟩
    · rfl
    · by_cases h : u = Zb a
      · subst h; simp
      · simp [h]
  right_inv := by
    intro y
    rcases y with ⟨u, s⟩ | ⟨⟨t, u, s⟩, h⟩
    · rcases u with u | t
      · rfl
      · simp
    · simp [h]

/-- `M ⊗ I_S` on `pub ⊕ (time ⊗ |0⟩_A)`, identity on the states with nonzero ancilla. -/
private noncomputable def liftS (M : Mat (Sum Unit (Fin J))) : Mat (Space J a n) :=
  Matrix.reindex (kap J a n).symm (kap J a n).symm
    (Matrix.fromBlocks (Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n))) 0 0 1)

private lemma liftS_apply (M : Mat (Sum Unit (Fin J))) (x y : Space J a n) :
    liftS J a n M x y = Matrix.fromBlocks (Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n))) 0 0 1
      (kap J a n x) (kap J a n y) := by
  simp [liftS, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma liftS_mul (M N : Mat (Sum Unit (Fin J))) :
    liftS J a n (M * N) = liftS J a n M * liftS J a n N := by
  unfold liftS
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  have : Matrix.kroneckerMap (· * ·) (M * N) (1 : Mat (Bits n)) =
      Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n)) *
        Matrix.kroneckerMap (· * ·) N (1 : Mat (Bits n)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [this]
  simp

private lemma liftS_one : liftS J a n (1 : Mat (Sum Unit (Fin J))) = 1 := by
  unfold liftS
  have : Matrix.kroneckerMap (· * ·) (1 : Mat (Sum Unit (Fin J))) (1 : Mat (Bits n)) = 1 :=
    Matrix.one_kronecker_one
  rw [this, Matrix.fromBlocks_one]
  simp

private lemma liftS_ct (M : Mat (Sum Unit (Fin J))) :
    liftS J a n M.conjTranspose = (liftS J a n M).conjTranspose := by
  unfold liftS
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
  have : Matrix.kroneckerMap (· * ·) M.conjTranspose (1 : Mat (Bits n)) =
      (Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n))).conjTranspose := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [this]
  simp

end liftS

section entries

variable (m a n : ℕ)

private lemma kap_inl (s : Bits n) : kap (2 ^ m) a n (Sum.inl s) = Sum.inl (Sum.inl (), s) := rfl

private lemma kap_inr_zero (t : Fin (2 ^ m)) (s : Bits n) :
    kap (2 ^ m) a n (Sum.inr (t, (Zb a, s))) = Sum.inl (Sum.inr t, s) := by
  simp [kap]

private lemma kap_inr_ne (t : Fin (2 ^ m)) (u : Bits a) (s : Bits n) (hu : u ≠ Zb a) :
    kap (2 ^ m) a n (Sum.inr (t, (u, s))) = Sum.inr ⟨(t, (u, s)), hu⟩ := by
  simp [kap, hu]

private lemma ancProj_apply (x y : Bits a × Bits n) :
    ancProj a n x y = if x.1 = Zb a ∧ y.1 = Zb a ∧ x.2 = y.2 then 1 else 0 := by
  unfold ancProj
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, iota]
  by_cases hx : x.1 = Zb a <;> by_cases hy : y.1 = Zb a
  · simp only [hx, hy, true_and]
    by_cases hxy : x.2 = y.2
    · rw [Finset.sum_eq_single x.2]
      · simp [hxy]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hxy]
      · intro b _
        by_cases h1 : x.2 = b
        · subst h1
          have : ¬ y.2 = x.2 := fun h => hxy h.symm
          simp [hxy, this]
        · simp [h1]
  · simp [hy]
  · simp [hx]
  · simp [hx]

private lemma dyadicW_eq (out : Bool) (c : ℝ) :
    dyadicW m a n out c = liftS (2 ^ m) a n (liftedW m out c) := by
  ext x y
  rw [liftS_apply]
  rcases x with s | ⟨t, u, s⟩ <;> rcases y with s' | ⟨t', u', s'⟩
  · simp [dyadicW, kap_inl, liftedW, Matrix.one_apply]
  · by_cases hu' : u' = Zb a
    · subst hu'; simp [dyadicW, kap_inl, kap_inr_zero, liftedW]
    · simp [dyadicW, kap_inl, kap_inr_ne m a n t' u' s' hu']
  · by_cases hu : u = Zb a
    · subst hu; simp [dyadicW, kap_inl, kap_inr_zero, liftedW]
    · simp [dyadicW, kap_inl, kap_inr_ne m a n t u s hu]
  · by_cases hu : u = Zb a <;> by_cases hu' : u' = Zb a
    · subst hu; subst hu'
      simp only [kap_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, liftedW,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hs : s = s' <;> simp [dyadicW, hs]
    · subst hu
      simp only [kap_inr_zero, kap_inr_ne m a n t' u' s' hu', Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have : (t, (Zb a, s)) ≠ (t', (u', s')) := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu' h.2.1.symm
      have hu'' : ¬ u' = (fun _ => false) := hu'
      simp [dyadicW, Ne.symm hu', this, hu'']
    · subst hu'
      simp only [kap_inr_zero, kap_inr_ne m a n t u s hu, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      have : (t, (u, s)) ≠ (t', (Zb a, s')) := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu h.2.1
      have hu'' : ¬ u = (fun _ => false) := hu
      simp [dyadicW, hu, this, hu'']
    · simp only [kap_inr_ne m a n t u s hu, kap_inr_ne m a n t' u' s' hu',
        Matrix.fromBlocks_apply₂₂]
      by_cases hp : (t, (u, s)) = (t', (u', s'))
      · simp only [Prod.mk.injEq] at hp
        obtain ⟨h1, h2, h3⟩ := hp
        subst h1; subst h2; subst h3
        simp [dyadicW, hu]
      · have hne : (⟨(t, (u, s)), hu⟩ : Rest (2 ^ m) a n) ≠ ⟨(t', (u', s')), hu'⟩ := by
          intro h; apply hp; exact congrArg Subtype.val h
        rw [Matrix.one_apply_ne hne]
        simp only [dyadicW, hu, false_and, if_false, hp]
        split_ifs <;> rfl

end entries

section entries2

variable (m a n : ℕ)

private lemma tR_ll (r : ℝ) (s s' : Bits n) :
    totalRot m a n r (Sum.inl s) (Sum.inl s') = ((r : ℂ) • (1 : Mat (Bits n))) s s' := rfl
private lemma tR_lr (r : ℝ) (s : Bits n) (p : Priv (2 ^ m) a n) :
    totalRot m a n r (Sum.inl s) (Sum.inr p) = (-Real.sqrt (1 - r ^ 2) : ℝ) •
      (if p.1 = ⟨0, pow_pos (by decide) _⟩ then (iota a n).conjTranspose s p.2 else 0) := rfl
private lemma tR_rl (r : ℝ) (p : Priv (2 ^ m) a n) (s : Bits n) :
    totalRot m a n r (Sum.inr p) (Sum.inl s) = (Real.sqrt (1 - r ^ 2) : ℝ) •
      (if p.1 = ⟨0, pow_pos (by decide) _⟩ then iota a n p.2 s else 0) := rfl
private lemma tR_rr (r : ℝ) (p p' : Priv (2 ^ m) a n) :
    totalRot m a n r (Sum.inr p) (Sum.inr p') = (1 : Mat (Priv (2 ^ m) a n)) p p' +
      (if p.1 = ⟨0, pow_pos (by decide) _⟩ ∧ p'.1 = ⟨0, pow_pos (by decide) _⟩ then
        ((r : ℂ) - 1) * ancProj a n p.2 p'.2 else 0) := rfl

private lemma totalRot_eq (r : ℝ) :
    totalRot m a n r = liftS (2 ^ m) a n (planeRot (2 ^ m) ⟨0, pow_pos (by decide) _⟩ r) := by
  ext x y
  rw [liftS_apply]
  rcases x with s | ⟨t, u, s⟩ <;> rcases y with s' | ⟨t', u', s'⟩
  · rw [tR_ll]
    simp [kap_inl, planeRot, Matrix.one_apply]
  · rw [tR_lr]
    generalize (⟨0, pow_pos (by decide) _⟩ : Fin (2 ^ m)) = j0
    by_cases hu' : u' = Zb a
    · subst hu'
      simp only [kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁,
        Matrix.kroneckerMap_apply, planeRot, Matrix.conjTranspose_apply, iota,
        Matrix.one_apply]
      by_cases ht : t' = j0 <;> by_cases hs : s' = s
      · subst ht; subst hs; simp [Complex.real_smul]
      · have : ¬ s = s' := fun h => hs h.symm
        simp [ht, hs, this, Complex.real_smul]
      · simp [ht, hs, Complex.real_smul]
      · have : ¬ s = s' := fun h => hs h.symm
        simp [ht, hs, this, Complex.real_smul]
    · have hu'' : ¬ u' = (fun _ => false) := hu'
      simp [kap_inl, kap_inr_ne m a n t' u' s' hu', Matrix.conjTranspose_apply, iota, hu'']
  · rw [tR_rl]
    generalize (⟨0, pow_pos (by decide) _⟩ : Fin (2 ^ m)) = j0
    by_cases hu : u = Zb a
    · subst hu
      simp only [kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁,
        Matrix.kroneckerMap_apply, planeRot, iota, Matrix.one_apply]
      by_cases ht : t = j0 <;> by_cases hs : s = s'
      · subst ht; subst hs; simp [Complex.real_smul]
      · simp [ht, hs, Complex.real_smul]
      · simp [ht, hs, Complex.real_smul]
      · simp [ht, hs, Complex.real_smul]
    · have hu'' : ¬ u = (fun _ => false) := hu
      simp [kap_inl, kap_inr_ne m a n t u s hu, iota, hu'']
  · rw [tR_rr, ancProj_apply]
    generalize (⟨0, pow_pos (by decide) _⟩ : Fin (2 ^ m)) = j0
    by_cases hu : u = Zb a <;> by_cases hu' : u' = Zb a
    · subst hu; subst hu'
      simp only [kap_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, planeRot,
        Matrix.one_apply]
      by_cases htt : t = t'
      · subst htt
        by_cases ht : t = j0
        · subst ht
          by_cases hs : s = s'
          · subst hs; simp
          · simp [hs]
        · by_cases hs : s = s'
          · subst hs; simp [ht]
          · simp [hs, ht]
      · have h1 : ¬ (t = j0 ∧ t' = j0) := fun h => htt (h.1.trans h.2.symm)
        have h2 : (t, (Zb a, s)) ≠ (t', (Zb a, s')) := by
          intro h; simp only [Prod.mk.injEq] at h; exact htt h.1
        simp [htt, h1, h2]
    · subst hu
      simp only [kap_inr_zero, kap_inr_ne m a n t' u' s' hu', Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Matrix.one_apply]
      have : (t, (Zb a, s)) ≠ (t', (u', s')) := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu' h.2.1.symm
      simp [this, Ne.symm hu', hu']
    · subst hu'
      simp only [kap_inr_zero, kap_inr_ne m a n t u s hu, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Matrix.one_apply]
      have : (t, (u, s)) ≠ (t', (Zb a, s')) := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu h.2.1
      simp [this, hu]
    · simp only [kap_inr_ne m a n t u s hu, kap_inr_ne m a n t' u' s' hu',
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hp : (t, (u, s)) = (t', (u', s'))
      · simp only [Prod.mk.injEq] at hp
        obtain ⟨h1, h2, h3⟩ := hp
        subst h1; subst h2; subst h3
        simp [hu]
      · have hne : (⟨(t, (u, s)), hu⟩ : Rest (2 ^ m) a n) ≠ ⟨(t', (u', s')), hu'⟩ := by
          intro h; apply hp; exact congrArg Subtype.val h
        simp [hp, hne, hu]

end entries2

section entries3

variable (m a n : ℕ)

private lemma sine_eq (w : ℝ) (hw : 0 ≤ w) : sine w = Real.sqrt (1 - cosine w ^ 2) := by
  unfold sine cosine
  have h1 : (0 : ℝ) < 1 + w / 2 := by linarith
  have : 1 - ((1 - w / 2) / (1 + w / 2)) ^ 2 = (2 * w) / (1 + w / 2) ^ 2 := by
    field_simp
    ring
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq h1.le]

private noncomputable def phase (j : Fin (2 ^ m)) : Space (2 ^ m) a n → ℂ :=
  Sum.elim (fun _ => 1) (fun p => if p.1 = j then Complex.I else 1)

private lemma update_eq (w : ℝ) (hw : 0 ≤ w) (j : Fin (2 ^ m)) :
    update (2 ^ m) a n w j =
      liftS (2 ^ m) a n (planeRot (2 ^ m) j (cosine w)) * Matrix.diagonal (phase m a n j) := by
  ext x y
  rw [Matrix.mul_diagonal, liftS_apply]
  rcases x with s | ⟨t, u, s⟩ <;> rcases y with s' | ⟨t', u', s'⟩
  · simp [update, kap_inl, planeRot, Matrix.one_apply, phase]
  · by_cases hu' : u' = Zb a
    · subst hu'
      simp only [update, kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁,
        Matrix.kroneckerMap_apply, planeRot, Matrix.conjTranspose_apply, iota,
        Matrix.one_apply, phase, Sum.elim_inr]
      rw [sine_eq w hw]
      by_cases ht : t' = j <;> by_cases hs : s' = s
      · subst ht; subst hs; simp; ring
      · have : ¬ s = s' := fun h => hs h.symm
        simp [ht, hs, this]
      · simp [ht, hs]
      · have : ¬ s = s' := fun h => hs h.symm
        simp [ht, hs, this]
    · have hu'' : ¬ u' = (fun _ => false) := hu'
      simp [update, kap_inl, kap_inr_ne m a n t' u' s' hu', Matrix.conjTranspose_apply, iota, hu'']
  · by_cases hu : u = Zb a
    · subst hu
      simp only [update, kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁,
        Matrix.kroneckerMap_apply, planeRot, iota, Matrix.one_apply, phase, Sum.elim_inl]
      rw [sine_eq w hw]
      by_cases ht : t = j <;> by_cases hs : s = s'
      · subst ht; subst hs; simp
      · simp [ht, hs]
      · simp [ht, hs]
      · simp [ht, hs]
    · have hu'' : ¬ u = (fun _ => false) := hu
      simp [update, kap_inl, kap_inr_ne m a n t u s hu, iota, hu'']
  · simp only [update, phase, Sum.elim_inr]
    by_cases hu : u = Zb a <;> by_cases hu' : u' = Zb a
    · subst hu; subst hu'
      simp only [kap_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, planeRot,
        Matrix.one_apply]
      by_cases htt : t = t'
      · subst htt
        by_cases ht : t = j
        · subst ht
          by_cases hs : s = s'
          · subst hs
            simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
            ring
          · simp [hs, ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
        · by_cases hs : s = s'
          · subst hs; simp [ht]
          · simp [hs, ht]
      · simp [htt]
    · subst hu
      simp only [kap_inr_zero, kap_inr_ne m a n t' u' s' hu', Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul]
      have hne : (Zb a, s) ≠ (u', s') := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu' h.1.symm
      by_cases htt : t = t'
      · subst htt
        by_cases ht : t = j
        · subst ht
          simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hne,
            Ne.symm hu', hu', Matrix.one_apply]
        · simp [ht, hne, Matrix.one_apply]
      · simp [htt]
    · subst hu'
      simp only [kap_inr_zero, kap_inr_ne m a n t u s hu, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, zero_mul]
      have hne : (u, s) ≠ (Zb a, s') := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu h.1
      by_cases htt : t = t'
      · subst htt
        by_cases ht : t = j
        · subst ht
          simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hne,
            hu, Matrix.one_apply]
        · simp [ht, hne, Matrix.one_apply]
      · simp [htt]
    · simp only [kap_inr_ne m a n t u s hu, kap_inr_ne m a n t' u' s' hu',
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hp : (t, (u, s)) = (t', (u', s'))
      · simp only [Prod.mk.injEq] at hp
        obtain ⟨h1, h2, h3⟩ := hp
        subst h1; subst h2; subst h3
        by_cases ht : t = j
        · subst ht
          simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hu]
        · simp [ht]
      · have hne : (⟨(t, (u, s)), hu⟩ : Rest (2 ^ m) a n) ≠ ⟨(t', (u', s')), hu'⟩ := by
          intro h; apply hp; exact congrArg Subtype.val h
        rw [if_neg hne, zero_mul]
        by_cases htt : t = t'
        · subst htt
          have hne2 : (u, s) ≠ (u', s') := by
            intro h; apply hp; rw [h]
          by_cases ht : t = j
          · subst ht
            simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hu, hne2]
          · simp [ht, hne2]
        · simp [htt]

end entries3

section commute

variable (m a n : ℕ)

private lemma phase_comm (j k : Fin (2 ^ m)) (hjk : j ≠ k) (r : ℝ) :
    Matrix.diagonal (phase m a n j) * liftS (2 ^ m) a n (planeRot (2 ^ m) k r) =
      liftS (2 ^ m) a n (planeRot (2 ^ m) k r) * Matrix.diagonal (phase m a n j) := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, liftS_apply]
  rcases x with s | ⟨t, u, s⟩ <;> rcases y with s' | ⟨t', u', s'⟩
  · simp [phase]
  · by_cases hu' : u' = Zb a
    · subst hu'
      simp only [kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply,
        planeRot, phase, Sum.elim_inl, Sum.elim_inr]
      by_cases ht : t' = j
      · subst ht; simp [hjk]
      · simp [ht]
    · simp [kap_inl, kap_inr_ne m a n t' u' s' hu', phase]
  · by_cases hu : u = Zb a
    · subst hu
      simp only [kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply,
        planeRot, phase, Sum.elim_inl, Sum.elim_inr]
      by_cases ht : t = j
      · subst ht; simp [hjk]
      · simp [ht]
    · simp [kap_inl, kap_inr_ne m a n t u s hu, phase]
  · simp only [phase, Sum.elim_inr]
    by_cases hu : u = Zb a <;> by_cases hu' : u' = Zb a
    · subst hu; subst hu'
      simp only [kap_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, planeRot]
      by_cases htt : t = t'
      · subst htt; ring
      · simp [htt]
    · subst hu
      simp [kap_inr_zero, kap_inr_ne m a n t' u' s' hu']
    · subst hu'
      simp [kap_inr_zero, kap_inr_ne m a n t u s hu]
    · simp only [kap_inr_ne m a n t u s hu, kap_inr_ne m a n t' u' s' hu',
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hp : (⟨(t, (u, s)), hu⟩ : Rest (2 ^ m) a n) = ⟨(t', (u', s')), hu'⟩
      · have := congrArg Subtype.val hp
        simp only [Prod.mk.injEq] at this
        obtain ⟨h1, h2, h3⟩ := this
        subst h1; subst h2; subst h3
        ring
      · simp [hp]

private lemma fold_cons1 {α : Type*} [Monoid α] (x : α) (L : List α) :
    (x :: L).foldl (fun acc U => U * acc) 1 = L.foldl (fun acc U => U * acc) 1 * x := by
  rw [List.foldl_cons, mul_one, fold_init]

private lemma fold_comm {α ι : Type*} [Monoid α] (D : ι → α) (X : α) (L : List ι)
    (h : ∀ j ∈ L, D j * X = X * D j) :
    (L.map D).foldl (fun acc U => U * acc) 1 * X = X * (L.map D).foldl (fun acc U => U * acc) 1 := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, fold_cons1]
    rw [mul_assoc, h l (List.mem_cons_self), ← mul_assoc, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),
      mul_assoc]

private lemma fold_split {α ι : Type*} [Monoid α] (G D : ι → α) (L : List ι) (hL : L.Nodup)
    (h : ∀ j k, j ≠ k → D j * G k = G k * D j) :
    (L.map (fun j => G j * D j)).foldl (fun acc U => U * acc) 1 =
      (L.map G).foldl (fun acc U => U * acc) 1 * (L.map D).foldl (fun acc U => U * acc) 1 := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.map_cons, List.map_cons, fold_cons1, fold_cons1, fold_cons1, ih hL.2]
    have hc := fold_comm D (G l) L (fun j hj => h j l (fun e => hL.1 (e ▸ hj)))
    calc (L.map G).foldl (fun acc U => U * acc) 1 * (L.map D).foldl (fun acc U => U * acc) 1 *
          (G l * D l)
        = (L.map G).foldl (fun acc U => U * acc) 1 *
            ((L.map D).foldl (fun acc U => U * acc) 1 * G l) * D l := by simp only [mul_assoc]
      _ = (L.map G).foldl (fun acc U => U * acc) 1 *
            (G l * (L.map D).foldl (fun acc U => U * acc) 1) * D l := by rw [hc]
      _ = _ := by simp only [mul_assoc]

end commute

section updatesF

variable (m a n : ℕ)

private lemma fold_prod {β : Type*} [CommMonoid β] (L : List β) :
    L.foldl (fun acc U => U * acc) 1 = L.prod := by
  induction L with
  | nil => simp
  | cons x L ih => rw [fold_cons1, ih, List.prod_cons, mul_comm]

private lemma phase_prod :
    Matrix.diagonal (∏ j : Fin (2 ^ m), phase m a n j) = privatePhase (2 ^ m) a n := by
  ext x y
  rw [Matrix.diagonal_apply, Finset.prod_apply]
  rcases x with s | p <;> rcases y with s' | p'
  · simp [phase, privatePhase, Matrix.one_apply]
  · simp [privatePhase]
  · simp [privatePhase]
  · simp only [phase, Sum.elim_inr, Sum.inr.injEq, privatePhase, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.prod_ite_eq]
    by_cases h : p = p' <;> simp [h]

private lemma updates_eq (w : ℝ) (hw : 0 ≤ w) :
    updates (2 ^ m) a n w =
      liftS (2 ^ m) a n (rotationProduct (2 ^ m) (cosine w)) * privatePhase (2 ^ m) a n := by
  unfold updates rotationProduct
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have hmap : (List.finRange (2 ^ m)).map (update (2 ^ m) a n w) =
      (List.finRange (2 ^ m)).map (fun j => liftS (2 ^ m) a n (planeRot (2 ^ m) j (cosine w)) *
        Matrix.diagonal (phase m a n j)) := by
    apply List.map_congr_left
    intro j _
    exact update_eq m a n w hw j
  rw [hmap, fold_split _ _ _ (List.nodup_finRange _)
    (fun j k hjk => phase_comm m a n j k hjk (cosine w))]
  congr 1
  · have := fold_map (liftS (2 ^ m) a n) (liftS_one _ _ _) (liftS_mul _ _ _)
      ((List.finRange (2 ^ m)).map (fun j => planeRot (2 ^ m) j (cosine w))) 1
    rw [liftS_one, List.map_map] at this
    rw [← this]
    rfl
  · have := fold_map (Matrix.diagonal (n := Space (2 ^ m) a n) (α := ℂ)) Matrix.diagonal_one
      (fun d₁ d₂ => (Matrix.diagonal_mul_diagonal d₁ d₂).symm)
      ((List.finRange (2 ^ m)).map (phase m a n)) 1
    have hd1 : Matrix.diagonal (1 : Space (2 ^ m) a n → ℂ) = 1 := Matrix.diagonal_one
    rw [hd1, List.map_map] at this
    rw [show (fun j => Matrix.diagonal (phase m a n j)) = (Matrix.diagonal ∘ phase m a n) from rfl,
      this, fold_prod, ← Fin.prod_univ_def, phase_prod]

end updatesF

section unitary

private lemma mix3_unitary (out : Bool) (r : ℝ) :
    (!![1, 0, 0; 0, mix out r false false, mix out r false true;
        0, mix out r true false, mix out r true true] : Matrix (Fin 3) (Fin 3) ℂ) *
      (!![1, 0, 0; 0, mix out r false false, mix out r false true;
        0, mix out r true false, mix out r true true] : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose = 1 := by
  have hs : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (1 + r ^ 2) ≠ 0 := by positivity
  set s := Real.sqrt (1 + r ^ 2) with hsdef
  have hsC : (s : ℂ) ^ 2 = 1 + (r : ℂ) ^ 2 := by exact_mod_cast hs
  have hsC0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  ext i j
  cases out <;>
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mix, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_ofReal, ← hsdef, Matrix.one_apply] <;>
    field_simp <;>
    (try ring_nf) <;> (try simp only [hsC]) <;> (try ring_nf) <;> done

private lemma top_unitary (m : ℕ) (out : Bool) (r : ℝ) :
    fb (timeMix (m + 1) m (mix out r)) * (fb (timeMix (m + 1) m (mix out r))).conjTranspose = 1 := by
  rw [reindex_r3 m (fb (timeMix (m + 1) m (mix out r))) (top_idOut m _), reindex_ct3, reindex_mul3,
    r3_top, mix3_unitary, Matrix.fromBlocks_one]
  simp

private lemma liftedW_unitary (c : ℝ) : ∀ (m : ℕ) (out : Bool),
    liftedW m out c * (liftedW m out c).conjTranspose = 1 := by
  intro m
  induction m with
  | zero =>
    intro out
    have h1 : liftedW 0 out c = 1 := by
      rw [liftedW_fb]
      unfold timeW
      simp [fb_one]
    rw [h1]
    simp
  | succ m ih =>
    intro out
    rw [liftedW_succ m out c]
    set A := ext0 m (liftedW m out c)
    set B := ext1 m (liftedW m out c)
    set T := fb (timeMix (m + 1) m (mix out (c ^ 2 ^ m)))
    have hA : A * A.conjTranspose = 1 := by
      simp only [A]; rw [← ext0_ct, ← ext0_mul, ih, ext0_one]
    have hB : B * B.conjTranspose = 1 := by
      simp only [B]; rw [← ext1_ct, ← ext1_mul, ih, ext1_one]
    have hT : T * T.conjTranspose = 1 := top_unitary m out _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc A * B * T * (T.conjTranspose * (B.conjTranspose * A.conjTranspose))
        = A * (B * (T * T.conjTranspose) * B.conjTranspose) * A.conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT, Matrix.mul_one, hB, Matrix.mul_one, hA]

private lemma rotationProduct_factor (m : ℕ) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    rotationProduct (2 ^ m) c = liftedW m true c * planeRot (2 ^ m) ⟨0, pow_pos (by decide) _⟩ (c ^ (2 ^ m)) *
      (liftedW m false c).conjTranspose := by
  rw [← dyadic_main c hc hc1 m]
  calc rotationProduct (2 ^ m) c
      = (liftedW m true c * (liftedW m true c).conjTranspose) * rotationProduct (2 ^ m) c *
          (liftedW m false c * (liftedW m false c).conjTranspose) := by
        rw [liftedW_unitary, liftedW_unitary, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end unitary

section final60

variable (m a n : ℕ)

private lemma privatePhase_diag :
    privatePhase (2 ^ m) a n =
      Matrix.diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => Complex.I)) := by
  ext x y
  rcases x with s | p <;> rcases y with s' | p' <;>
    simp [privatePhase, Matrix.diagonal_apply, Matrix.one_apply]

private lemma phase_comm_dyadic (out : Bool) (c : ℝ) :
    (dyadicW m a n out c).conjTranspose * privatePhase (2 ^ m) a n =
      privatePhase (2 ^ m) a n * (dyadicW m a n out c).conjTranspose := by
  rw [privatePhase_diag]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases x with s | p <;> rcases y with s' | p'
  · simp
  · simp [Matrix.conjTranspose_apply, dyadicW]
  · simp [Matrix.conjTranspose_apply, dyadicW]
  · simp only [Sum.elim_inr]; ring

end final60

/-- §6.1, eq. (60), p.26: complete update-product factorization. -/
theorem solution (m a n : ℕ) (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) :
    updates (2^m) a n w = dyadicW m a n true (cosine w) *
      totalRot m a n ((cosine w)^(2^m)) * privatePhase (2^m) a n *
      (dyadicW m a n false (cosine w)).conjTranspose := by
  have hc : 0 < cosine w := by
    unfold cosine
    apply div_pos <;> linarith
  have hc1 : cosine w < 1 := by
    unfold cosine
    rw [div_lt_one (by linarith)]
    linarith
  rw [updates_eq m a n w hw.le, rotationProduct_factor m (cosine w) hc hc1, liftS_mul, liftS_mul,
    liftS_ct, ← dyadicW_eq, ← dyadicW_eq, ← totalRot_eq]
  rw [Matrix.mul_assoc _ (dyadicW m a n false (cosine w)).conjTranspose, phase_comm_dyadic,
    ← Matrix.mul_assoc]
