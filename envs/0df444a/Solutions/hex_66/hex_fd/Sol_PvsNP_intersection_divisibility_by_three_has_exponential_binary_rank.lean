-- Prove2me | solution 1 for PvsNP.intersection_divisibility_by_three_has_exponential_binary_rank
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:20:58.912876+00:00
-- url     : https://prove2.me/submissions/848dbb45-292c-4e28-9ce9-342e5d9ec9d5

import Mathlib

namespace PvsNP.IntersectionZetaRank

open scoped BigOperators Matrix

variable {Index : Type*} [Fintype Index] [DecidableEq Index]

abbrev Coeff := ZMod 2
abbrev Table (Index : Type*) := Matrix (Finset Index) (Finset Index) Coeff

def zeta : Table Index := fun a b => if b ⊆ a then 1 else 0

def intersection (value : Finset Index → Coeff) : Table Index :=
  fun a b => value (a ∩ b)

theorem zeta_square : (zeta : Table Index) * zeta = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have collection : (Finset.univ.filter fun x : Finset Index => x ⊆ a ∧ b ⊆ x) =
      Finset.Icc b a := by
    ext x
    simp [Finset.mem_Icc, and_comm]
  calc
    ∑ x, zeta a x * zeta x b =
        ∑ x : Finset Index, if x ⊆ a ∧ b ⊆ x then (1 : Coeff) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ⊆ a <;> by_cases hb : b ⊆ x <;> simp [zeta, hx, hb]
    _ = ((Finset.Icc b a).card : Coeff) := by
      rw [← Finset.sum_filter, collection]
      simp
    _ = if a = b then 1 else 0 := by
      by_cases h : b ⊆ a
      · rw [Finset.card_Icc_finset h]
        by_cases same : a = b
        · subst b
          simp
        · have difference : a.card - b.card ≠ 0 := by
            have strict : b.card < a.card := Finset.card_lt_card (lt_of_le_of_ne h (Ne.symm same))
            omega
          rw [if_neg same, Nat.cast_pow]
          exact zero_pow difference
      · have empty : Finset.Icc b a = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨left, right⟩ := Finset.mem_Icc.mp hx
          exact h (left.trans right)
        have neq : a ≠ b := fun he => h (he ▸ Finset.Subset.refl _)
        simp [empty, neq]

theorem factor (value : Finset Index → Coeff) :
    zeta * Matrix.diagonal (zeta.mulVec value) * (zeta : Table Index)ᵀ = intersection value := by
  have twice : (zeta : Table Index).mulVec (zeta.mulVec value) = value := by
    rw [Matrix.mulVec_mulVec, zeta_square, Matrix.one_mulVec]
  ext a b
  conv_rhs => rw [← twice]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, intersection, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  simp only [zeta, Finset.subset_inter_iff]
  by_cases left : x ⊆ a <;> by_cases right : x ⊆ b <;> simp [left, right]

theorem rank_intersection (value : Finset Index → Coeff) :
    (intersection value).rank = (Matrix.diagonal (zeta.mulVec value)).rank := by
  let diag := Matrix.diagonal ((zeta : Table Index).mulVec value)
  have factored : zeta * diag * (zeta : Table Index)ᵀ = intersection value := factor value
  have trans_sq : (zeta : Table Index)ᵀ * zetaᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose (zeta_square (Index := Index))
  have undo : zeta * intersection value * (zeta : Table Index)ᵀ = diag := by
    rw [← factored]
    calc
      zeta * (zeta * diag * zetaᵀ) * zetaᵀ =
          (zeta * zeta) * diag * (zetaᵀ * zetaᵀ) := by simp only [Matrix.mul_assoc]
      _ = diag := by rw [zeta_square, trans_sq, one_mul, mul_one]
  apply le_antisymm
  · rw [← factored]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · change diag.rank ≤ _
    rw [← undo]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

def residueParity (set : Finset Index) (r : ℕ) : Coeff :=
  ∑ t ∈ set.powerset, if t.card % 3 = r then 1 else 0

def pattern (n r : ℕ) : Coeff :=
  if n = 0 then (if r = 0 then 1 else 0) else (if (n + r) % 3 = 0 then 0 else 1)

theorem pattern_succ (n r : ℕ) (small : r < 3) :
    pattern (n + 1) r = pattern n r + pattern n ((r + 2) % 3) := by
  by_cases zero : n = 0
  · subst n
    interval_cases r <;> decide
  · simp only [pattern, if_neg zero, if_neg (Nat.succ_ne_zero n)]
    split <;> split <;> split <;> first | decide | omega

omit [Fintype Index] in
theorem residueParity_insert (set : Finset Index) {a : Index} (outside : a ∉ set)
    (r : ℕ) (small : r < 3) :
    residueParity (insert a set) r =
      residueParity set r + residueParity set ((r + 2) % 3) := by
  unfold residueParity
  rw [Finset.sum_powerset_insert outside]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.card_insert_of_notMem (fun ha => outside (Finset.mem_powerset.mp ht ha))]
  have same : (t.card + 1) % 3 = r ↔ t.card % 3 = (r + 2) % 3 := by omega
  simp only [same]

omit [Fintype Index] in
theorem residueParity_eq (set : Finset Index) (r : ℕ) (small : r < 3) :
    residueParity set r = pattern set.card r := by
  induction set using Finset.induction_on generalizing r with
  | empty =>
      simp only [residueParity, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
        Nat.zero_mod, pattern]
      by_cases h : r = 0 <;> simp [h, eq_comm]
  | @insert a set outside ih =>
      rw [residueParity_insert set outside r small, Finset.card_insert_of_notMem outside,
        pattern_succ _ r small, ih r small, ih _ (Nat.mod_lt _ (by decide))]

def residueZero (set : Finset Index) : Coeff := if set.card % 3 = 0 then 1 else 0

theorem zeta_residueZero (set : Finset Index) :
    (zeta : Table Index).mulVec residueZero set = pattern set.card 0 := by
  rw [← residueParity_eq set 0 (by decide)]
  simp only [Matrix.mulVec, dotProduct, zeta, ite_mul, one_mul, zero_mul, residueParity,
    residueZero, ← Finset.sum_filter]
  congr 1
  ext t
  simp [Finset.mem_powerset]

/-- Toggling one available coordinate provides an injection into nonzero diagonal entries. -/
theorem rank_residueZero (pivot : Index) :
    (2 : ℕ) ^ (Fintype.card Index - 1) ≤ (intersection (residueZero (Index := Index))).rank := by
  rw [rank_intersection, Matrix.rank_diagonal]
  let source := (Finset.univ.erase pivot).powerset
  have absent (s : ↥source) : pivot ∉ s.val := by
    intro member
    exact (Finset.mem_erase.mp (Finset.mem_powerset.mp s.property member)).1 rfl
  let select (s : ↥source) : Finset Index :=
    if s.val.card % 3 = 0 then insert pivot s.val else s.val
  have selected (s : ↥source) :
      (zeta : Table Index).mulVec residueZero (select s) ≠ 0 := by
    rw [zeta_residueZero]
    dsimp only [select]
    by_cases rem : s.val.card % 3 = 0
    · rw [if_pos rem, Finset.card_insert_of_notMem (absent s)]
      have next : (s.val.card + 1) % 3 ≠ 0 := by omega
      simp [pattern, next]
    · rw [if_neg rem]
      have nonempty : s.val.card ≠ 0 := by omega
      simp [pattern, rem, nonempty]
  let descend (s : ↥source) : {i // (zeta : Table Index).mulVec residueZero i ≠ 0} :=
    ⟨select s, selected s⟩
  have erases (s : ↥source) : (select s).erase pivot = s.val := by
    unfold select
    split
    · exact Finset.erase_insert (absent s)
    · exact Finset.erase_eq_of_notMem (absent s)
  have injective : Function.Injective descend := by
    intro s t same
    apply Subtype.ext
    have core : select s = select t := congrArg Subtype.val same
    have erasure := congrArg (fun a => a.erase pivot) core
    rwa [erases s, erases t] at erasure
  have capacity := Fintype.card_le_of_injective descend injective
  rw [Fintype.card_coe] at capacity
  dsimp [source] at capacity
  rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at capacity
  exact capacity

end PvsNP.IntersectionZetaRank

theorem solution {Index : Type} [Fintype Index] [DecidableEq Index] (pivot : Index) :
    (2 : ℕ) ^ (Fintype.card Index - 1) ≤
      Matrix.rank (fun (a b : Finset Index) => if (a ∩ b).card % 3 = 0 then (1 : ZMod 2) else 0) := by
  exact PvsNP.IntersectionZetaRank.rank_residueZero pivot
