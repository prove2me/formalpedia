-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_quaternary_contraction_matrices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:12:32.234126+00:00
-- url     : https://prove2.me/submissions/08a9cdfa-765b-4eae-8c07-99382146283e

import Mathlib

set_option autoImplicit false

open Finset

theorem solution (q : (Fin 4 → Bool) → ℂ) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a : Bool → Bool → Bool → Bool → Fin 4 → Bool)
    (ha : ∀ bi bj bk bl, a bi bj bk bl i = bi ∧ a bi bj bk bl j = bj ∧
      a bi bj bk bl k = bk ∧ a bi bj bk bl l = bl) (s : ℂ) :
    ((∀ x, q x ≠ 0 → (∑ m, (x m).toNat) % 2 = 0) →
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then (if bi then -s else 1) else 0) * q (a bi bj bk bl) =
          if bk = bl then
            (if bk then q (fun m => decide (m = k ∨ m = l)) - s * q (fun _ => true)
              else q (fun _ => false) - s * q (fun m => decide (m = i ∨ m = j)))
          else 0) ∧
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then 0 else (if bi then -s else 1)) * q (a bi bj bk bl) =
          if bk = bl then 0
          else
            (if bk then q (fun m => decide (m = j ∨ m = k)) - s * q (fun m => decide (m = i ∨ m = k))
              else q (fun m => decide (m = j ∨ m = l)) - s * q (fun m => decide (m = i ∨ m = l))))) ∧
    ((∀ x, q x ≠ 0 → (∑ m, (x m).toNat) % 2 = 1) →
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then (if bi then -s else 1) else 0) * q (a bi bj bk bl) =
          if bk = bl then 0
          else
            (if bk then q (fun m => decide (m = k)) - s * q (fun m => decide (m ≠ l))
              else q (fun m => decide (m = l)) - s * q (fun m => decide (m ≠ k)))) ∧
      (∀ bk bl : Bool,
        ∑ bi, ∑ bj, (if bi = bj then 0 else (if bi then -s else 1)) * q (a bi bj bk bl) =
          if bk = bl then
            (if bk then q (fun m => decide (m ≠ i)) - s * q (fun m => decide (m ≠ j))
              else q (fun m => decide (m = j)) - s * q (fun m => decide (m = i)))
          else 0)) := by
  classical
  have cover0 : ∀ i j k l m : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      m = i ∨ m = j ∨ m = k ∨ m = l := by decide
  have cover : ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l :=
    fun m => cover0 i j k l m hij hik hil hjk hjl hkl
  have hval : ∀ bi bj bk bl (f : Fin 4 → Bool), f i = bi → f j = bj → f k = bk → f l = bl →
      a bi bj bk bl = f := by
    intro bi bj bk bl f h1 h2 h3 h4
    funext m
    obtain ⟨e1, e2, e3, e4⟩ := ha bi bj bk bl
    rcases cover m with rfl | rfl | rfl | rfl
    · rw [e1, h1]
    · rw [e2, h2]
    · rw [e3, h3]
    · rw [e4, h4]
  have hU : (univ : Finset (Fin 4)) = {i, j, k, l} := by
    ext m; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact cover m
  have hsum : ∀ bi bj bk bl, ∑ m, (a bi bj bk bl m).toNat =
      bi.toNat + bj.toNat + bk.toNat + bl.toNat := by
    intro bi bj bk bl
    obtain ⟨e1, e2, e3, e4⟩ := ha bi bj bk bl
    rw [hU, sum_insert (by simp [hij, hik, hil]), sum_insert (by simp [hjk, hjl]),
      sum_insert (by simp [hkl]), sum_singleton, e1, e2, e3, e4]
    ring
  have hz : ∀ (e : ℕ), (∀ x, q x ≠ 0 → (∑ m, (x m).toNat) % 2 = e) →
      ∀ bi bj bk bl, (bi.toNat + bj.toNat + bk.toNat + bl.toNat) % 2 ≠ e →
        q (a bi bj bk bl) = 0 := by
    intro e hq bi bj bk bl hne
    by_contra h
    exact hne ((hsum bi bj bk bl) ▸ hq _ h)
  have hP : ∀ bk bl, ∑ bi, ∑ bj, (if bi = bj then (if bi then -s else 1) else 0) * q (a bi bj bk bl)
      = q (a false false bk bl) - s * q (a true true bk bl) := by
    intro bk bl; simp only [Fintype.sum_bool]; simp; ring
  have hM : ∀ bk bl, ∑ bi, ∑ bj, (if bi = bj then 0 else (if bi then -s else 1)) * q (a bi bj bk bl)
      = q (a false true bk bl) - s * q (a true false bk bl) := by
    intro bk bl; simp only [Fintype.sum_bool]; simp; ring
  have nji := hij.symm
  have nki := hik.symm
  have nli := hil.symm
  have nkj := hjk.symm
  have nlj := hjl.symm
  have nlk := hkl.symm
  -- identification of the eight relevant strings
  have A0000 : a false false false false = fun _ => false := hval _ _ _ _ _ rfl rfl rfl rfl
  have A1111 : a true true true true = fun _ => true := hval _ _ _ _ _ rfl rfl rfl rfl
  have A1100 : a true true false false = fun m => decide (m = i ∨ m = j) :=
    hval _ _ _ _ _ (by simp) (by simp) (by simp [nki, nkj]) (by simp [nli, nlj])
  have A0011 : a false false true true = fun m => decide (m = k ∨ m = l) :=
    hval _ _ _ _ _ (by simp [hik, hil]) (by simp [hjk, hjl]) (by simp) (by simp)
  have A0101 : a false true false true = fun m => decide (m = j ∨ m = l) :=
    hval _ _ _ _ _ (by simp [hij, hil]) (by simp) (by simp [nkj, hkl]) (by simp)
  have A1001 : a true false false true = fun m => decide (m = i ∨ m = l) :=
    hval _ _ _ _ _ (by simp) (by simp [nji, hjl]) (by simp [nki, hkl]) (by simp)
  have A0110 : a false true true false = fun m => decide (m = j ∨ m = k) :=
    hval _ _ _ _ _ (by simp [hij, hik]) (by simp) (by simp) (by simp [nlj, nlk])
  have A1010 : a true false true false = fun m => decide (m = i ∨ m = k) :=
    hval _ _ _ _ _ (by simp) (by simp [nji, hjk]) (by simp) (by simp [nli, nlk])
  have B1000 : a true false false false = fun m => decide (m = i) :=
    hval _ _ _ _ _ (by simp) (by simp [nji]) (by simp [nki]) (by simp [nli])
  have B0100 : a false true false false = fun m => decide (m = j) :=
    hval _ _ _ _ _ (by simp [hij]) (by simp) (by simp [nkj]) (by simp [nlj])
  have B0010 : a false false true false = fun m => decide (m = k) :=
    hval _ _ _ _ _ (by simp [hik]) (by simp [hjk]) (by simp) (by simp [nlk])
  have B0001 : a false false false true = fun m => decide (m = l) :=
    hval _ _ _ _ _ (by simp [hil]) (by simp [hjl]) (by simp [hkl]) (by simp)
  have B0111 : a false true true true = fun m => decide (m ≠ i) :=
    hval _ _ _ _ _ (by simp) (by simp [nji]) (by simp [nki]) (by simp [nli])
  have B1011 : a true false true true = fun m => decide (m ≠ j) :=
    hval _ _ _ _ _ (by simp [hij]) (by simp) (by simp [nkj]) (by simp [nlj])
  have B1101 : a true true false true = fun m => decide (m ≠ k) :=
    hval _ _ _ _ _ (by simp [hik]) (by simp [hjk]) (by simp) (by simp [nlk])
  have B1110 : a true true true false = fun m => decide (m ≠ l) :=
    hval _ _ _ _ _ (by simp [hil]) (by simp [hjl]) (by simp [hkl]) (by simp)
  refine ⟨fun hq => ⟨?_, ?_⟩, fun hq => ⟨?_, ?_⟩⟩
  · intro bk bl
    rw [hP]
    cases bk <;> cases bl
    · simp only [if_true, Bool.false_eq_true, if_false]; rw [A0000, A1100]
    · rw [hz 0 hq _ _ _ _ (by decide), hz 0 hq _ _ _ _ (by decide)]; simp
    · rw [hz 0 hq _ _ _ _ (by decide), hz 0 hq _ _ _ _ (by decide)]; simp
    · simp only [if_true]; rw [A0011, A1111]
  · intro bk bl
    rw [hM]
    cases bk <;> cases bl
    · rw [hz 0 hq _ _ _ _ (by decide), hz 0 hq _ _ _ _ (by decide)]; simp
    · simp only [Bool.false_eq_true, if_false]; rw [A0101, A1001]
    · simp only [Bool.true_eq_false, if_false, if_true]; rw [A0110, A1010]
    · rw [hz 0 hq _ _ _ _ (by decide), hz 0 hq _ _ _ _ (by decide)]; simp
  · intro bk bl
    rw [hP]
    cases bk <;> cases bl
    · rw [hz 1 hq _ _ _ _ (by decide), hz 1 hq _ _ _ _ (by decide)]; simp
    · simp only [Bool.false_eq_true, if_false]; rw [B0001, B1101]
    · simp only [Bool.true_eq_false, if_false, if_true]; rw [B0010, B1110]
    · rw [hz 1 hq _ _ _ _ (by decide), hz 1 hq _ _ _ _ (by decide)]; simp
  · intro bk bl
    rw [hM]
    cases bk <;> cases bl
    · simp only [if_true, Bool.false_eq_true, if_false]; rw [B0100, B1000]
    · rw [hz 1 hq _ _ _ _ (by decide), hz 1 hq _ _ _ _ (by decide)]; simp
    · rw [hz 1 hq _ _ _ _ (by decide), hz 1 hq _ _ _ _ (by decide)]; simp
    · simp only [if_true]; rw [B0111, B1011]
