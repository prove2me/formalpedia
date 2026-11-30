-- Prove2me | solution 1 for StrictCommutator.adjacent_swap_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T21:49:14.35354+00:00
-- url     : https://prove2.me/submissions/b6afbedc-33ab-4323-adff-d109444a4061

import Mathlib
import Definitions.hex_a6.hex_63.Def_FrozenGapCommutator

namespace StrictCommutator

theorem appendData_assoc (a b c : AffineData) :
    appendData (appendData a b) c =
      appendData a (appendData b c) := by
  cases a
  cases b
  cases c
  simp only [appendData, AffineData.mk.injEq, pow_add]
  exact ⟨by ring, by ring, by ring⟩

theorem wordData_append (u v : Word) :
    wordData (u ++ v) = appendData (wordData u) (wordData v) := by
  induction u with
  | nil =>
      simp [wordData, appendData]
  | cons b u ih =>
      change appendData (letterData b) (wordData (u ++ v)) =
        appendData (appendData (letterData b) (wordData u)) (wordData v)
      rw [ih]
      exact (appendData_assoc (letterData b) (wordData u) (wordData v)).symm

theorem clockK_append (u v : Word) :
    clockK (u ++ v) = clockK u + clockK v := by
  change (wordData (u ++ v)).k = (wordData u).k + (wordData v).k
  rw [wordData_append]
  rfl

theorem clockP_append (u v : Word) :
    clockP (u ++ v) = clockP u + clockP v := by
  change (wordData (u ++ v)).p = (wordData u).p + (wordData v).p
  rw [wordData_append]
  rfl

/-- The concatenation law for the integer intercept. -/
theorem numerator_append (u v : Word) :
    numerator (u ++ v) =
      3 ^ clockP v * numerator u + 2 ^ clockK u * numerator v := by
  change (wordData (u ++ v)).n =
    3 ^ (wordData v).p * (wordData u).n +
      2 ^ (wordData u).k * (wordData v).n
  rw [wordData_append]
  rfl

/-- Part (1): all three composition laws at once. -/
theorem composition_law (u v : Word) :
    clockK (u ++ v) = clockK u + clockK v ∧
    clockP (u ++ v) = clockP u + clockP v ∧
    numerator (u ++ v) =
      3 ^ clockP v * numerator u + 2 ^ clockK u * numerator v :=
  ⟨clockK_append u v, clockP_append u v, numerator_append u v⟩

/-- The commutator is exactly the difference of the two middle intercepts. -/
theorem commutator_formula (x y : Word) :
    commutator x y =
      ((3 ^ clockP y * numerator x + 2 ^ clockK x * numerator y : ℕ) : ℤ) -
      ((3 ^ clockP x * numerator y + 2 ^ clockK y * numerator x : ℕ) : ℤ) := by
  simp [commutator, numerator_append]

/-- Swapping the middle words changes the full intercept by the
   common-prefix/common-suffix factor times the middle commutator. -/
theorem full_swap_difference (u x y v : Word) :
    ((numerator (((u ++ x) ++ y) ++ v) : ℤ) -
      (numerator (((u ++ y) ++ x) ++ v) : ℤ)) =
      ((2 ^ clockK u * 3 ^ clockP v : ℕ) : ℤ) * commutator x y := by
  have h1 : ((u ++ x) ++ y) ++ v = u ++ ((x ++ y) ++ v) := by simp
  have h2 : ((u ++ y) ++ x) ++ v = u ++ ((y ++ x) ++ v) := by simp
  rw [h1, h2, numerator_append u, numerator_append u, numerator_append (x ++ y),
    numerator_append (y ++ x), clockP_append (x ++ y) v, clockP_append (y ++ x) v,
    clockP_append x y, clockP_append y x, clockK_append x y, clockK_append y x]
  unfold commutator
  push_cast
  ring

theorem coprime_pow_right' {m a e : ℕ}
    (h : Nat.Coprime m a) : Nat.Coprime m (a ^ e) := by
  by_cases he : e = 0
  · simp [he]
  · have hepos : 0 < e := by omega
    exact (Nat.coprime_pow_right_iff hepos m a).2 h

/-- Part (2), the commutator obstruction.
   Both full words are assumed to be identity laps modulo m.
   The intercept divisibilities yield the commutator divisibility. -/
theorem commutator_obstruction
    {m : ℕ} (hm : Nat.Coprime m 6)
    (u x y v : Word)
    (hxy : LapIdentityMod m (((u ++ x) ++ y) ++ v))
    (hyx : LapIdentityMod m (((u ++ y) ++ x) ++ v)) :
    (m : ℤ) ∣ commutator x y := by
  rcases hxy with ⟨hxyN, _hxyClock⟩
  rcases hyx with ⟨hyxN, _hyxClock⟩
  have hxyZ :
      (m : ℤ) ∣ (numerator (((u ++ x) ++ y) ++ v) : ℤ) := by
    exact_mod_cast hxyN
  have hyxZ :
      (m : ℤ) ∣ (numerator (((u ++ y) ++ x) ++ v) : ℤ) := by
    exact_mod_cast hyxN
  have hdiff :
      (m : ℤ) ∣
        ((numerator (((u ++ x) ++ y) ++ v) : ℤ) -
          (numerator (((u ++ y) ++ x) ++ v) : ℤ)) :=
    Int.dvd_sub hxyZ hyxZ
  rw [full_swap_difference u x y v] at hdiff

  have hm2 : Nat.Coprime m 2 :=
    Nat.Coprime.of_dvd_right (by norm_num : 2 ∣ 6) hm
  have hm3 : Nat.Coprime m 3 :=
    Nat.Coprime.of_dvd_right (by norm_num : 3 ∣ 6) hm
  have hm2pow : Nat.Coprime m (2 ^ clockK u) :=
    coprime_pow_right' hm2
  have hm3pow : Nat.Coprime m (3 ^ clockP v) :=
    coprime_pow_right' hm3
  have hm2powZ : IsCoprime (m : ℤ) ((2 ^ clockK u : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hm2pow
  have hm3powZ : IsCoprime (m : ℤ) ((3 ^ clockP v : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hm3pow
  have hfactor : IsCoprime (m : ℤ)
      (((2 ^ clockK u * 3 ^ clockP v : ℕ) : ℤ)) := by
    simpa only [Int.natCast_mul] using hm2powZ.mul_right hm3powZ
  exact hfactor.dvd_of_dvd_mul_left hdiff

/-- Part (3): a small explicit nonzero commutator. -/
example : commutator [false] [true] = (-1935360 : ℤ) := by
  norm_num [commutator, numerator, wordData, letterData, appendData]

theorem adjacent_swap_obstruction {m : ℕ} (hm : Nat.Coprime m 6)
    (u v : Word)
    (h12 : LapIdentityMod m (u ++ [false, true] ++ v))
    (h21 : LapIdentityMod m (u ++ [true, false] ++ v)) :
    m ∣ 35 := by
  have h12' : LapIdentityMod m (((u ++ [false]) ++ [true]) ++ v) := by
    simpa [List.append_assoc] using h12
  have h21' : LapIdentityMod m (((u ++ [true]) ++ [false]) ++ v) := by
    simpa [List.append_assoc] using h21

  have hcomm : (m : ℤ) ∣ commutator [false] [true] :=
    commutator_obstruction hm u [false] [true] v h12' h21'

  have hnum : commutator [false] [true] = -1935360 := by
    norm_num [commutator, numerator, wordData, appendData, letterData]

  have hdivZ : (m : ℤ) ∣ (1935360 : ℤ) := by
    rw [hnum] at hcomm
    simpa using hcomm

  have hdiv : m ∣ 1935360 := by
    exact_mod_cast hdivZ

  have hfactor : 2 ^ 11 * 3 ^ 3 ∣ 6 ^ 11 := by
    norm_num

  have hcop6 : Nat.Coprime m (6 ^ 11) :=
    Nat.Coprime.pow_right 11 hm

  have hcop : Nat.Coprime m (2 ^ 11 * 3 ^ 3) :=
    Nat.Coprime.of_dvd_right hfactor hcop6

  have hfactorization : 1935360 = (2 ^ 11 * 3 ^ 3) * 35 := by
    norm_num

  rw [hfactorization] at hdiv
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdiv


end StrictCommutator

theorem solution {m : ℕ} (hm : Nat.Coprime m 6) (u v : StrictCommutator.Word) (h12 : StrictCommutator.LapIdentityMod m (u ++ [false, true] ++ v)) (h21 : StrictCommutator.LapIdentityMod m (u ++ [true, false] ++ v)) : m ∣ 35 := StrictCommutator.adjacent_swap_obstruction hm u v h12 h21
