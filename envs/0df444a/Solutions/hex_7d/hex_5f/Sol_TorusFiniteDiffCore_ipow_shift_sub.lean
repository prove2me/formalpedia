-- Prove2me | solution 1 for TorusFiniteDiffCore.ipow_shift_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:36:23.976779+00:00
-- url     : https://prove2.me/submissions/348afbdc-d077-4c03-8f3e-7b81e60021a9

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem solution (d : Nat) :
    ∃ (coeffs : Nat → Int), ∀ t : Int,
      ipow (t + 1) d - ipow t d = sumUpTo d (fun j => coeffs j * ipow t j) := by
  -- Helper: t * sumUpTo n (c j * t^j) = sumUpTo (n+1) (shifted c j * t^j)
  have hmul_sum : ∀ (n : Nat) (c : Nat → Int) (t : Int),
      t * sumUpTo n (fun j => c j * ipow t j) =
        sumUpTo (n + 1) (fun j => (if j = 0 then 0 else c (j - 1)) * ipow t j) := by
    intro n c t
    induction n with
    | zero =>
      unfold sumUpTo
      simp [sumUpTo]
    | succ n ih =>
      change t * (sumUpTo n (fun j => c j * ipow t j) + c n * ipow t n) =
             sumUpTo (n + 1) (fun j => (if j = 0 then 0 else c (j - 1)) * ipow t j) +
             (if n + 1 = 0 then 0 else c (n + 1 - 1)) * ipow t (n + 1)
      rw [Int.mul_add, ih]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hterm : t * (c n * ipow t n) = c n * ipow t (n + 1) := by
        change t * (c n * ipow t n) = c n * (t * ipow t n)
        rw [← Int.mul_assoc, Int.mul_comm t (c n), Int.mul_assoc]
      rw [hterm]
  have hadd_sum : ∀ (n : Nat) (f g : Nat → Int),
      sumUpTo n f + sumUpTo n g = sumUpTo n (fun j => f j + g j) := by
    intro n f g
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold sumUpTo
      dsimp only
      rw [← ih]
      omega
  induction d with
  | zero =>
    refine ⟨fun _ => 0, fun t => ?_⟩
    unfold ipow sumUpTo; omega
  | succ d ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨fun j =>
      (if j = 0 then 0 else c (j - 1)) +
      (if j < d then c j else 0) +
      (if j = d then 1 else 0), fun t => ?_⟩
    have hstep : ipow (t + 1) (d + 1) - ipow t (d + 1) =
        t * (ipow (t + 1) d - ipow t d) + (ipow (t + 1) d - ipow t d) + ipow t d := by
      change (t + 1) * ipow (t + 1) d - t * ipow t d = _
      have h1 : (t + 1) * ipow (t + 1) d = t * ipow (t + 1) d + ipow (t + 1) d := by
        rw [Int.add_mul, Int.one_mul]
      have h2 : t * (ipow (t + 1) d - ipow t d) = t * ipow (t + 1) d - t * ipow t d :=
        Int.mul_sub t (ipow (t + 1) d) (ipow t d)
      omega
    rw [hstep, hc t, hmul_sum d c t]
    have hpad : sumUpTo d (fun j => c j * ipow t j) =
        sumUpTo (d + 1) (fun j => (if j < d then c j else 0) * ipow t j) := by
      have heq_pre : ∀ m : Nat, m ≤ d →
          sumUpTo m (fun j => c j * ipow t j) =
          sumUpTo m (fun j => (if j < d then c j else 0) * ipow t j) := by
        intro m
        induction m with
        | zero => intros; rfl
        | succ m ihm =>
          intro hm
          unfold sumUpTo
          rw [ihm (by omega)]
          have hlt : m < d := by omega
          simp [hlt]
      change sumUpTo d (fun j => c j * ipow t j) =
             sumUpTo d (fun j => (if j < d then c j else 0) * ipow t j) +
             (if d < d then c d else 0) * ipow t d
      rw [heq_pre d (Nat.le_refl d)]
      simp
    have hlast : ipow t d = sumUpTo (d + 1) (fun j => (if j = d then 1 else 0) * ipow t j) := by
      have hz : ∀ m : Nat, m ≤ d →
          sumUpTo m (fun j => (if j = d then 1 else 0) * ipow t j) = 0 := by
        intro m
        induction m with
        | zero => intros; rfl
        | succ m ihm =>
          intro hm
          unfold sumUpTo
          rw [ihm (by omega)]
          have hne : m ≠ d := by omega
          simp [hne]
      change ipow t d = sumUpTo d (fun j => (if j = d then 1 else 0) * ipow t j) +
                        (if d = d then 1 else 0) * ipow t d
      rw [hz d (Nat.le_refl d)]
      simp
    rw [hpad, hlast, hadd_sum, hadd_sum]
    -- Pointwise equality of summands
    have hpt : ∀ (m : Nat) (f g : Nat → Int), (∀ j, f j = g j) → sumUpTo m f = sumUpTo m g := by
      intro m f g hfg
      induction m with
      | zero => rfl
      | succ m ihm => unfold sumUpTo; rw [ihm, hfg m]
    apply hpt
    intro j
    rw [← Int.add_mul, ← Int.add_mul]
