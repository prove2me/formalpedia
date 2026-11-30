-- Prove2me | solution 1 for LefebvreVariations.erdos_406_of_le_pow_100000
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:56:31.444787+00:00
-- url     : https://prove2.me/submissions/d7571967-fbe0-4457-96d2-d6df0406a18b

import Mathlib

/-!
# Powers of two up to `2 ^ 100000` with base-3 digits in `{0, 1}`

* A member is `2 ^ k` with `k ≤ 100000` (`Nat.pow_le_pow_iff_right`).
* Digit `j` of `n` in base 3 is `n / 3 ^ j % 3` (`Nat.getD_digits`); if it is `2`, then `2` is in
  `Nat.digits 3 n`, so `digits ⊆ [0, 1]` fails.
* For `j < 28`, digit `j` of `n` equals digit `j` of `n % 3 ^ 28`.
* Kernel check: for every `k ≤ 100000` except `0, 2, 8`, one of the 28 low digits of
  `2 ^ k % 3 ^ 28` is `2` (`decide +kernel`, split into pieces of 10000).
* `1`, `4 = 11₃`, `256 = 100111₃` are members by direct computation.
-/

/-- `if c then x else y` through `Bool.rec`. -/
def e406bi {α : Sort _} (c : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x c

/-- `3 ^ 28`. -/
def e406T : Nat := 22876792454961

/-- Some digit among the lowest `J` base-3 digits of `x` is `2`. -/
def e406two (J : Nat) : Nat → Bool :=
  Nat.rec (fun _ => false) (fun _ rec x => e406bi ((x % 3).beq 2) true (rec (x / 3))) J

/-- `e406two 28 (2 ^ k % 3 ^ 28)` for `k0 ≤ k < k0 + c`. -/
def e406chk (c : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true)
    (fun _ rec k => e406bi (e406two 28 (2 ^ k % e406T)) (rec (k + 1)) false) c

theorem e406two_sound (J : Nat) : ∀ x, e406two J x = true → ∃ j < J, x / 3 ^ j % 3 = 2 := by
  induction J with
  | zero => intro x h; exact (Bool.false_ne_true h).elim
  | succ J ih =>
    intro x h
    change e406bi ((x % 3).beq 2) true (e406two J (x / 3)) = true at h
    cases h1 : (x % 3).beq 2 <;> rw [h1] at h
    · obtain ⟨j, hj, hd⟩ := ih (x / 3) h
      refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hd
    · exact ⟨0, by omega, by simpa using Nat.eq_of_beq_eq_true h1⟩

theorem e406chk_sound (c : Nat) : ∀ k0, e406chk c k0 = true →
    ∀ k, k0 ≤ k → k < k0 + c → e406two 28 (2 ^ k % e406T) = true := by
  induction c with
  | zero => intro k0 _ k h1 h2; omega
  | succ c ih =>
    intro k0 h k h1 h2
    change e406bi (e406two 28 (2 ^ k0 % e406T)) (e406chk c (k0 + 1)) false = true at h
    cases h3 : e406two 28 (2 ^ k0 % e406T) <;> rw [h3] at h
    · exact (Bool.false_ne_true h).elim
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact h3
      · exact ih (k0 + 1) h k h1 (by omega)

theorem e406_ok0 : e406chk 9991 9 = true := by decide +kernel
theorem e406_ok1 : e406chk 10000 10000 = true := by decide +kernel
theorem e406_ok2 : e406chk 10000 20000 = true := by decide +kernel
theorem e406_ok3 : e406chk 10000 30000 = true := by decide +kernel
theorem e406_ok4 : e406chk 10000 40000 = true := by decide +kernel
theorem e406_ok5 : e406chk 10000 50000 = true := by decide +kernel
theorem e406_ok6 : e406chk 10000 60000 = true := by decide +kernel
theorem e406_ok7 : e406chk 10000 70000 = true := by decide +kernel
theorem e406_ok8 : e406chk 10000 80000 = true := by decide +kernel
theorem e406_ok9 : e406chk 10001 90000 = true := by decide +kernel
theorem e406_small : ∀ k ∈ [1, 3, 4, 5, 6, 7], e406two 28 (2 ^ k % e406T) = true := by
  decide +kernel

theorem e406_all (k : Nat) (hk : k ≤ 100000) (h0 : k ≠ 0) (h2 : k ≠ 2) (h8 : k ≠ 8) :
    e406two 28 (2 ^ k % e406T) = true := by
  by_cases hs : k < 9
  · exact e406_small k (by interval_cases k <;> simp_all)
  have := e406chk_sound
  rcases (show k < 10000 ∨ (10000 ≤ k ∧ k < 20000) ∨ (20000 ≤ k ∧ k < 30000) ∨
    (30000 ≤ k ∧ k < 40000) ∨ (40000 ≤ k ∧ k < 50000) ∨ (50000 ≤ k ∧ k < 60000) ∨
    (60000 ≤ k ∧ k < 70000) ∨ (70000 ≤ k ∧ k < 80000) ∨ (80000 ≤ k ∧ k < 90000) ∨
    (90000 ≤ k) by omega) with h | h | h | h | h | h | h | h | h | h
  · exact this _ _ e406_ok0 k (by omega) (by omega)
  · exact this _ _ e406_ok1 k h.1 (by omega)
  · exact this _ _ e406_ok2 k h.1 (by omega)
  · exact this _ _ e406_ok3 k h.1 (by omega)
  · exact this _ _ e406_ok4 k h.1 (by omega)
  · exact this _ _ e406_ok5 k h.1 (by omega)
  · exact this _ _ e406_ok6 k h.1 (by omega)
  · exact this _ _ e406_ok7 k h.1 (by omega)
  · exact this _ _ e406_ok8 k h.1 (by omega)
  · exact this _ _ e406_ok9 k h (by omega)

/-- A digit `2` among the low 28 digits of `n % 3 ^ 28` is a digit `2` of `n`. -/
theorem two_mem_digits {n : Nat} (h : e406two 28 (n % e406T) = true) : 2 ∈ Nat.digits 3 n := by
  obtain ⟨j, hj, hd⟩ := e406two_sound 28 _ h
  have hdig : n / 3 ^ j % 3 = 2 := by
    have hdv : 3 ^ j * 3 ∣ 3 ^ 28 := by
      rw [← pow_succ]; exact Nat.pow_dvd_pow 3 (by omega)
    rw [← Nat.mod_mul_right_div_self] at hd ⊢
    rwa [show e406T = 3 ^ 28 from rfl, Nat.mod_mod_of_dvd n hdv] at hd
  have hg := Nat.getD_digits n j (b := 3) (by norm_num)
  rw [hdig, List.getD_eq_getElem?_getD] at hg
  cases hx : (Nat.digits 3 n)[j]? with
  | none => rw [hx] at hg; simp at hg
  | some a =>
    rw [hx] at hg
    simp only [Option.getD_some] at hg
    subst hg
    exact List.mem_of_getElem? hx

theorem solution :
    { n : ℕ | n.isPowerOfTwo ∧ n ≤ 2 ^ 100000 ∧ Nat.digits 3 n ⊆ [0, 1] } = {1, 4, 256} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, hle, hsub⟩
    have hk : k ≤ 100000 := by
      by_contra h
      exact absurd hle (not_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    by_contra hne
    have h0 : k ≠ 0 := by rintro rfl; simp at hne
    have h2 : k ≠ 2 := by rintro rfl; simp at hne
    have h8 : k ≠ 8 := by rintro rfl; simp at hne
    have := hsub (two_mem_digits (e406_all k hk h0 h2 h8))
    simp at this
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, rfl⟩, Nat.one_le_two_pow, by norm_num⟩
    · exact ⟨⟨2, rfl⟩, (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ 100000 by norm_num) : 2 ^ 2 ≤ 2 ^ 100000), by norm_num⟩
    · exact ⟨⟨8, rfl⟩, (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ 100000 by norm_num) : 2 ^ 8 ≤ 2 ^ 100000), by norm_num⟩
