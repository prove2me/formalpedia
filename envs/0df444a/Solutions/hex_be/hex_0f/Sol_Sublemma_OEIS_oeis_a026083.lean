-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a026083
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:09:44.645491+00:00
-- url     : https://prove2.me/submissions/a199dc28-f8ea-4755-8716-3f9fc5f954a4

import Mathlib
import Definitions.hex_99.hex_8a.Def_Sublemma_Rem_oeis_a026083

set_option autoImplicit false

open Problem

namespace Problem

def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | m+1, k => T m (k-1) + T m k + T m (k+1)

lemma T_symm : ∀ m k, T m (-k) = T m k
  | 0, k => by simp [T]
  | m+1, k => by
    simp only [T]
    rw [show -k - 1 = -(k+1) by ring, show -k + 1 = -(k-1) by ring, T_symm m (k+1), T_symm m k, T_symm m (k-1)]
    ring

lemma R : ∀ m (k : ℤ), (k-1-m) * T m (k-1) + k * T m k + (k+1+m) * T m (k+1) = 0
  | 0, k => by simp only [T]; split_ifs <;> push_cast <;> linarith
  | m+1, k => by
    have h1 := R m (k-1)
    have h2 := R m k
    have h3 := R m (k+1)
    simp only [T]
    rw [show k - 1 - 1 = k - 2 by ring, show k - 1 + 1 = k by ring,
      show k + 1 - 1 = k by ring, show k + 1 + 1 = k + 2 by ring] at *
    push_cast
    linear_combination h1 + h2 + h3

def W (n : ℕ) (P : ℤ → Prop) : Set (Fin (n+1) → ℤ) :=
  {s | s 0 = 0 ∧ P (s (Fin.last _)) ∧ ∀ i : Fin n,
    (i.val < 3 → |s i.succ - s i.castSucc| = 1) ∧ (3 ≤ i.val → |s i.succ - s i.castSucc| ≤ 1)}

lemma step_iff (n : ℕ) (v y : ℤ) :
    ((n < 3 → |y - v| = 1) ∧ (3 ≤ n → |y - v| ≤ 1)) ↔ (v = y - 1 ∨ v = y + 1 ∨ (3 ≤ n ∧ v = y)) := by
  rw [abs_eq (by norm_num), abs_le]; omega

lemma W_succ (n : ℕ) (y : ℤ) :
    W (n+1) (· = y) = (fun t : Fin (n+1) → ℤ => (Fin.snoc t y : Fin (n+2) → ℤ)) ''
      W n (fun v => v = y - 1 ∨ v = y + 1 ∨ (3 ≤ n ∧ v = y)) := by
  ext s
  simp only [W, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h0, hl, hs⟩
    refine ⟨Fin.init s, ⟨by simpa [Fin.init] using h0, ?_, fun i => ?_⟩, by rw [← hl]; exact Fin.snoc_init_self s⟩
    · have := hs (Fin.last n)
      simp only [Fin.succ_last, hl, Fin.val_last] at this
      exact (step_iff ..).1 this
    · have := hs i.castSucc
      rwa [Fin.succ_castSucc, Fin.val_castSucc] at this
  · rintro ⟨t, ⟨h0, hl, hs⟩, rfl⟩
    refine ⟨by rw [show (0 : Fin (n+2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]; exact h0, by simp,
      fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
      exact (step_iff ..).2 hl
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.val_castSucc]
      exact hs j

def D : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | n+1, y => D n (y-1) + D n (y+1) + (if 3 ≤ n then D n y else 0)

lemma W_count : ∀ n y, (W n (· = y)).Finite ∧ (W n (· = y)).ncard = D n y
  | 0, y => by
    rw [show W 0 (· = y) = if y = 0 then {0} else ∅ by
      ext s; split_ifs with h <;> simp [W, funext_iff, Fin.forall_fin_one, h]; omega]
    split_ifs with h <;> simp [D, h]
  | n+1, y => by
    have inj : Function.Injective (fun t : Fin (n+1) → ℤ => (Fin.snoc t y : Fin (n+2) → ℤ)) :=
      fun a b h => by simpa using congrArg Fin.init h
    obtain ⟨f1, c1⟩ := W_count n (y-1)
    obtain ⟨f2, c2⟩ := W_count n (y+1)
    obtain ⟨f3, c3⟩ := W_count n y
    have d : ∀ a b, a ≠ b → Disjoint (W n (· = a)) (W n (· = b)) :=
      fun a b h => Set.disjoint_left.2 fun s ⟨_, x, _⟩ ⟨_, z, _⟩ => h (x ▸ z)
    rw [W_succ, Set.ncard_image_of_injective _ inj]
    by_cases h : 3 ≤ n
    · rw [show W n _ = W n (· = y-1) ∪ W n (· = y+1) ∪ W n (· = y) by ext; simp only [W, h]; aesop]
      refine ⟨((f1.union f2).union f3).image _, ?_⟩
      rw [Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨d _ _ (by omega), d _ _ (by omega)⟩) (f1.union f2) f3,
        Set.ncard_union_eq (d _ _ (by omega)) f1 f2, c1, c2, c3]
      simp [D, h]
    · rw [show W n _ = W n (· = y-1) ∪ W n (· = y+1) by ext; simp only [W, h]; aesop]
      refine ⟨(f1.union f2).image _, ?_⟩
      rw [Set.ncard_union_eq (d _ _ (by omega)) f1 f2, c1, c2]
      simp [D, h]

lemma D_T : ∀ (m : ℕ) (y : ℤ),
    (D (m+3) y : ℤ) = T m (y-3) + 3 * T m (y-1) + 3 * T m (y+1) + T m (y+3)
  | 0, y => by simp only [D, T]; push_cast; ring_nf
  | m+1, y => by
    rw [show D (m+1+3) y = D (m+3) (y-1) + D (m+3) (y+1) + D (m+3) y by simp [D]]
    push_cast
    rw [D_T m (y-1), D_T m (y+1), D_T m y]
    simp only [T]
    ring_nf

theorem solution_main :
    ∀ n : ℕ, 7 ≤ n →
      (n : ℤ) * a n + (-3 * n + 5) * a (n - 1) + (-(n : ℤ) - 6) * a (n - 2) +
        3 * ((n : ℤ) - 5) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 6 := ⟨n - 6, by omega⟩
  have a_eq m : (a (m+3) : ℤ) = 2 * T m 3 + 6 * T m 1 := by
    rw [show a (m+3) = (W (m+3) (· = 0)).ncard from rfl, (W_count _ _).2, D_T]
    norm_num
    rw [T_symm m 3, T_symm m 1]
    ring
  rw [show M + 6 - 1 = M + 2 + 3 by omega, show M + 6 - 2 = M + 1 + 3 by omega,
    show M + 6 - 3 = M + 3 by omega, show M + 6 = M + 3 + 3 by omega, a_eq, a_eq, a_eq, a_eq]
  simp only [T]
  norm_num
  have s1 := T_symm M 1
  have s2 := T_symm M 2
  have r1 := R M 1
  have r3 := R M 3
  have r5 := R M 5
  norm_num at s1 s2 r1 r3 r5
  rw [s1, s2]
  linear_combination 2 * r5 + 6 * r3 + 4 * r1

end Problem

theorem solution :
    ∀ n : ℕ, 7 ≤ n →
      (n : ℤ) * a n + (-3 * n + 5) * a (n - 1) + (-(n : ℤ) - 6) * a (n - 2) +
        3 * ((n : ℤ) - 5) * a (n - 3) = 0 := Problem.solution_main
