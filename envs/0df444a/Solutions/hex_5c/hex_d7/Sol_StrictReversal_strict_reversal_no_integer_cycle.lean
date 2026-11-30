-- Prove2me | solution 1 for StrictReversal.strict_reversal_no_integer_cycle
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-30T04:53:06.735274+00:00
-- url     : https://prove2.me/submissions/142cfb94-5d01-42ba-89aa-767e27ad4032

import Lean
import Definitions.hex_c4.hex_2f.Def_StrictFrozenGapReversalData

/-! Knight cancellation for the chronological strict affine maps.
    The positive defect estimate below uses only small, fixed residue tables. -/
namespace StrictReversal



theorem clockK_append (u v : Word) : clockK (u ++ v) = clockK u + clockK v := by
  induction u with
  | nil => simp [clockK]
  | cons a u ih => simp [clockK, ih, Nat.add_assoc]

theorem clockP_append (u v : Word) : clockP (u ++ v) = clockP u + clockP v := by
  induction u with
  | nil => simp [clockP]
  | cons a u ih => simp [clockP, ih, Nat.add_assoc]

theorem clockP_reverse (u : Word) : clockP u.reverse = clockP u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [List.reverse_cons, clockP_append, clockP, ih, Nat.add_comm]

theorem clockK_reverse (u : Word) : clockK u.reverse = clockK u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [List.reverse_cons, clockK_append, clockK, ih, Nat.add_comm]

theorem numerator_append (u v : Word) :
    numerator (u ++ v) = 3 ^ clockP v * numerator u + 2 ^ clockK u * numerator v := by
  induction u with
  | nil => simp [numerator, clockK]
  | cons a u ih =>
    simp only [List.cons_append, numerator, clockK, clockP_append, Nat.pow_add, ih]
    grind


/-- Subtraction-free form of W62.1, over the natural raw numerators. -/
theorem reversal_identity (u : Word) :
    32 * numerator (framed u) + 2 ^ 16 * 3 ^ 10 * numerator u.reverse =
      27 * numerator (true :: (u.reverse ++ [false])) +
        2 ^ 16 * 3 ^ 10 * numerator u + 35 * 3 ^ (clockP u + 13) := by
  simp only [framed, numerator, clockP_append, clockK_reverse, clockP_reverse,
    numerator_append]
  change
    32 * (3 ^ (clockP u + 10) * 189 + 2 ^ 11 * (3 ^ 10 * numerator u +
      2 ^ clockK u * 5103)) + 2 ^ 16 * 3 ^ 10 * numerator u.reverse =
    27 * (3 ^ (clockP u + 7) * 5103 + 2 ^ 16 * (3 ^ 7 * numerator u.reverse +
      2 ^ clockK u * 189)) + 2 ^ 16 * 3 ^ 10 * numerator u +
      35 * 3 ^ (clockP u + 13)
  simp only [Nat.pow_add]
  grind


/-- Divisibility can be propagated between two cuts using just the additive rotation identity. -/
theorem rotation_balance (a b : Word)
    (h : 3 ^ clockP (a ++ b) ≤ 2 ^ clockK (a ++ b)) :
    2 ^ clockK b * numerator (a ++ b) =
      3 ^ clockP b * numerator (b ++ a) + defect (a ++ b) * numerator b := by
  have hh := Nat.add_sub_of_le h
  change 3 ^ clockP (a ++ b) + defect (a ++ b) = 2 ^ clockK (a ++ b) at hh
  rw [clockP_append, clockK_append, Nat.pow_add, Nat.pow_add] at hh
  simp only [numerator_append]
  grind

theorem pow_mod_period (a t m e : Nat) (h : a ^ t % m = 1)
    (hm : 1 < m) : a ^ e % m = a ^ (e % t) % m := by
  calc
    a ^ e % m = a ^ (e % t + t * (e / t)) % m :=
      congrArg (fun x : Nat => a ^ x % m) (Nat.mod_add_div e t).symm
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ t), h,
        Nat.one_pow, Nat.mod_eq_of_lt hm, Nat.mul_one, Nat.mod_mod]

theorem clock_parity (w : Word) : clockK w % 2 = clockP w % 2 := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases a <;> simp only [clockK, clockP, k, p] <;> omega

theorem clocks_framed (u : Word) :
    27 ≤ clockK (framed u) ∧ 17 ≤ clockP (framed u) := by
  simp only [framed, clockK, clockP, k, p, clockK_append, clockP_append]
  omega

theorem mod_pow_two_ge {a k : Nat} (h : a ≤ k) : 2 ^ k % 2 ^ a = 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, Nat.mul_mod]
  simp

theorem small_odd_candidate_impossible (k p d : Nat) (hk : 6 ≤ k) (hp : 2 ≤ p)
    (hko : k % 2 = 1) (hpo : p % 2 = 1) (hd : 0 < d ∧ d ≤ 35)
    (hgap : 2 ^ k = 3 ^ p + d) : False := by
  have h8 : 2 ^ k % 8 = 0 := mod_pow_two_ge (a := 3) (by omega)
  have hp8 := pow_mod_period 3 2 8 p (by decide) (by decide)
  rw [hpo] at hp8
  have hm8 := congrArg (· % 8) hgap
  rw [h8, Nat.add_mod, hp8] at hm8
  have hk3 := pow_mod_period 2 2 3 k (by decide) (by decide)
  rw [hko] at hk3
  have hp3 : 3 ^ p % 3 = 0 := by
    rw [Nat.pow_mod]
    rw [Nat.zero_pow (by omega : 0 < p), Nat.zero_mod]
  have hm3 := congrArg (· % 3) hgap
  rw [hk3, Nat.add_mod, hp3] at hm3
  change 0 = (3 + d % 8) % 8 at hm8
  change 2 = (0 + d % 3) % 3 at hm3
  have hcand : d = 5 ∨ d = 29 := by omega
  rcases hcand with rfl | rfl
  · have h64 : 2 ^ k % 64 = 0 := mod_pow_two_ge (a := 6) hk
    have hm64 := congrArg (· % 64) hgap
    rw [h64, Nat.add_mod] at hm64
    change 0 = (3 ^ p % 64 + 5) % 64 at hm64
    have hp64 : 3 ^ p % 64 = 59 := by omega
    rw [pow_mod_period 3 16 64 p (by decide) (by decide)] at hp64
    have htab : ∀ i : Fin 16, 3 ^ (i : Nat) % 64 = 59 → (i : Nat) = 11 := by
      decide
    have h11 : p % 16 = 11 := htab ⟨p % 16, Nat.mod_lt _ (by decide)⟩ hp64
    have h17p := pow_mod_period 3 16 17 p (by decide) (by decide)
    rw [h11] at h17p
    have hm17 := congrArg (· % 17) hgap
    rw [Nat.add_mod, h17p, pow_mod_period 2 8 17 k (by decide) (by decide)] at hm17
    change 2 ^ (k % 8) % 17 = 12 at hm17
    have ht : ∀ i : Fin 8, 2 ^ (i : Nat) % 17 ≠ 12 := by decide
    exact ht ⟨k % 8, Nat.mod_lt _ (by decide)⟩ hm17
  · have hp9 : 3 ^ p % 9 = 0 := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [Nat.pow_add, Nat.mul_mod]
      simp
    have hm9 := congrArg (· % 9) hgap
    rw [Nat.add_mod, hp9, pow_mod_period 2 6 9 k (by decide) (by decide)] at hm9
    change 2 ^ (k % 6) % 9 = 2 at hm9
    have htab : ∀ i : Fin 6, 2 ^ (i : Nat) % 9 = 2 → (i : Nat) = 1 := by
      decide
    have hk6 : k % 6 = 1 := htab ⟨k % 6, Nat.mod_lt _ (by decide)⟩ hm9
    have hm7 := congrArg (· % 7) hgap
    rw [pow_mod_period 2 6 7 k (by decide) (by decide), hk6, Nat.add_mod] at hm7
    change 2 = (3 ^ p % 7 + 1) % 7 at hm7
    have h1 : 3 ^ p % 7 = 1 := by omega
    rw [pow_mod_period 3 6 7 p (by decide) (by decide)] at h1
    have ht : ∀ i : Fin 6, 3 ^ (i : Nat) % 7 = 1 → (i : Nat) = 0 := by decide
    have hp6 : p % 6 = 0 := ht ⟨p % 6, Nat.mod_lt _ (by decide)⟩ h1
    omega

/-- A direct bound, independent of any logarithmic separation theorem. -/
theorem framed_defect_gt_35 (u : Word) (h : 0 < defect (framed u)) :
    35 < defect (framed u) := by
  let k := clockK (framed u)
  let p := clockP (framed u)
  let d := defect (framed u)
  have ⟨hk, hp⟩ := clocks_framed u
  change 27 ≤ k at hk
  change 17 ≤ p at hp
  have hpar : k % 2 = p % 2 := clock_parity _
  change 0 < d at h
  change 35 < d
  have heq : 2 ^ k = 3 ^ p + d := by
    dsimp [d, defect, k, p] at h ⊢
    omega
  apply Classical.byContradiction
  intro hn
  have hd : 0 < d ∧ d ≤ 35 := ⟨h, by omega⟩
  by_cases hpo : p % 2 = 1
  · exact small_odd_candidate_impossible k p d (by omega) (by omega)
      (hpar.trans hpo) hpo hd heq
  · let a := 2 ^ (k / 2)
    let b := 3 ^ (p / 2)
    have hk2 : k = (k / 2) * 2 := by omega
    have hp2 : p = (p / 2) * 2 := by omega
    have hab : a ^ 2 = b ^ 2 + d := by
      calc
        a ^ 2 = 2 ^ k := by rw [← Nat.pow_mul, ← hk2]
        _ = 3 ^ p + d := heq
        _ = b ^ 2 + d := by rw [← Nat.pow_mul, ← hp2]
    have hba : b < a := by
      apply Classical.byContradiction
      intro hnot
      have hh := Nat.pow_le_pow_left (show a ≤ b by omega) 2
      omega
    have hm : 6 ≤ k / 2 := by omega
    have hbig : 64 ≤ a := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hex : a = b + (a - b) := by omega
    have hh : a ≤ d := by
      have hfac : d = (a - b) * (a + b) := by
        have hs := congrArg (fun x : Nat => x ^ 2) hex
        grind
      rw [hfac]
      calc
        a ≤ a + b := Nat.le_add_right _ _
        _ = 1 * (a + b) := by simp
        _ ≤ (a - b) * (a + b) := Nat.mul_le_mul_right _ (by omega)
    omega


theorem defect_gcd_three (w : Word) (hp : 0 < clockP w) (h : 0 < defect w) :
    Nat.gcd (defect w) 3 = 1 := by
  let P := clockP w
  let K := clockK w
  let d := defect w
  have hgap : 2 ^ K = 3 ^ P + d := by
    dsimp [d, defect, K, P]
    unfold defect at h
    omega
  have h3 : 3 ^ P % 3 = 0 := by
    rw [Nat.pow_mod, show 3 % 3 = 0 by decide, Nat.zero_pow hp, Nat.zero_mod]
  have hd := congrArg (· % 3) hgap
  rw [Nat.add_mod, h3, Nat.zero_add, Nat.mod_mod,
    pow_mod_period 2 2 3 K (by decide) (by decide)] at hd
  have hk : K % 2 = 0 ∨ K % 2 = 1 := by omega
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases hk with hk | hk <;> rw [hk] at hd <;> rw [← hd] <;> decide

theorem cancel_three_pow {d m p : Nat} (h : Nat.gcd d 3 = 1)
    (hdiv : d ∣ 3 ^ p * m) : d ∣ m := by
  have hh : Nat.gcd d (3 ^ p) = 1 := Nat.gcd_pow_right_of_gcd_eq_one h
  have hh' := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hdiv
  simpa [hh] using hh'

theorem rotation_dvd {w z : Word} (hRot : Rot w z) (hp : 0 < clockP w)
    (hd : 0 < defect w) (h : defect w ∣ numerator w) :
    defect w ∣ numerator z := by
  obtain ⟨a, b, rfl, rfl⟩ := hRot
  have hle : 3 ^ clockP (a ++ b) ≤ 2 ^ clockK (a ++ b) := by
    unfold defect at hd
    omega
  have hh := Nat.dvd_mul_left_of_dvd h (2 ^ clockK b)
  rw [rotation_balance a b hle] at hh
  have hrest := (Nat.dvd_add_iff_left (Nat.dvd_mul_right (defect (a ++ b)) (numerator b))).mpr hh
  exact cancel_three_pow (defect_gcd_three _ hp hd) hrest

theorem framed_reverse (u : Word) :
    (framed u).reverse = true :: (u.reverse ++ [false]) := by
  simp [framed, List.reverse_cons, List.reverse_append]

theorem palindrome_forces_defect_dvd_35 (u : Word) (hpal : u.reverse = u)
    (hrot : Rot (framed u) (framed u).reverse)
    (hd : 0 < defect (framed u)) (hclose : defect (framed u) ∣ numerator (framed u)) :
    defect (framed u) ∣ 35 := by
  have hp : 0 < clockP (framed u) := Nat.lt_of_lt_of_le (by decide) (clocks_framed u).2
  have hr := rotation_dvd hrot hp hd hclose
  rw [framed_reverse] at hr
  have hi := reversal_identity u
  rw [hpal] at hi hr
  have heq : 32 * numerator (framed u) =
      27 * numerator (true :: (u ++ [false])) + 35 * 3 ^ (clockP u + 13) := by omega
  have hdvd := Nat.dvd_mul_left_of_dvd hclose 32
  rw [heq] at hdvd
  have hh := (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd hr 27)).mpr hdvd
  rw [Nat.mul_comm] at hh
  exact cancel_three_pow (defect_gcd_three _ hp hd) hh

/-- Palindromic interior and actual reverse-conjugacy exclude positive integral closure. -/
theorem strict_reversal_no_integer_cycle (u : Word) (hpal : u.reverse = u)
    (hrot : Rot (framed u) (framed u).reverse) (hd : 0 < defect (framed u)) :
    ¬ defect (framed u) ∣ numerator (framed u) := by
  intro hclose
  exact Nat.not_le_of_gt (framed_defect_gt_35 u hd)
    (Nat.le_of_dvd (by decide) (palindrome_forces_defect_dvd_35 u hpal hrot hd hclose))

/-- The exact signed identity, with the exponent written as the full clock minus four. -/
theorem reversal_identity_int (u : Word) :
    32 * (numerator (framed u) : Int) - 27 * (numerator (framed u).reverse : Int) =
      2 ^ 16 * 3 ^ 10 * ((numerator u : Int) - (numerator u.reverse : Int)) +
        35 * 3 ^ (clockP (framed u) - 4) := by
  have hc : clockP (framed u) - 4 = clockP u + 13 := by
    simp only [framed, clockP, p, clockP_append]
    omega
  rw [hc, framed_reverse]
  have hi := congrArg (fun x : Nat => (x : Int)) (reversal_identity u)
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hi
  grind

end StrictReversal

open StrictReversal in
theorem solution (u : Word) (hpal : u.reverse = u)
    (hrot : Rot (framed u) (framed u).reverse) (hd : 0 < defect (framed u)) :
    ¬ defect (framed u) ∣ numerator (framed u) := StrictReversal.strict_reversal_no_integer_cycle u hpal hrot hd
