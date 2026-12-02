-- Prove2me | solution 1 for LucknerPhilpott2026.B_prime
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:05:53.868383+00:00
-- url     : https://prove2.me/submissions/50c6f20d-bfd6-4fb0-8952-bcbaf436ea49

import Mathlib.Tactic.ReduceModChar
import Mathlib.NumberTheory.LucasPrimality
import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open LucknerPhilpott2026

namespace LP

abbrev A1 : ℕ := 124703827160493827160493827160493827160493827160493827035790
abbrev P1 : List ℕ := [2, 5, 3, 7, 11, 101, 73, 137, 37, 13, 333667, 19, 52579, 757,
  440334654777631, 70541929, 14175966169]
abbrev PS : List ℕ := [3, 5, 17, 257, 65537, 641, 6700417]
abbrev PR : List ℕ := [3, 7, 31, 11, 151, 631, 23311, 18837001, 41, 61681, 4278255361, 414721,
  44479210368001, 331, 61, 1321]

theorem composite_of_dvd {N p : ℕ} (hp : 2 ≤ p) (hpN : p < N) (hd : p ∣ N) : IsComposite N :=
  ⟨by omega, Nat.not_prime_of_dvd_of_lt hd hp hpN⟩

theorem P1_facts : ∀ p ∈ P1, p ∣ A1 ∧ 2 ≤ p ∧ p < 10 ^ 15 := by decide

theorem pow_add_216 (j : ℕ) (hj : 1 ≤ j) : 10 ^ (j + 216) ≡ 10 ^ j [MOD A1] := by
  obtain ⟨u, hu⟩ : ∃ u, 10 ^ 216 = u + 1 := ⟨10 ^ 216 - 1, by
    have := Nat.one_le_pow 216 10 (by norm_num); omega⟩
  have hQ : A1 / 10 ∣ u := by
    have h : A1 / 10 ∣ 10 ^ 216 - 1 := by decide
    rw [hu] at h; simpa using h
  have h10 : 10 ∣ 10 ^ j := dvd_pow_self 10 (by omega)
  have hA : A1 ∣ 10 ^ j * u := by
    have := mul_dvd_mul h10 hQ
    rwa [show 10 * (A1 / 10) = A1 by decide] at this
  have e : 10 ^ (j + 216) = 10 ^ j + 10 ^ j * u := by rw [pow_add, hu]; ring
  rw [e]
  exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hA)).symm

theorem pow_reduce (d : ℕ) (hd : 1 ≤ d) :
    ∃ t, 1 ≤ t ∧ t ≤ 216 ∧ 10 ^ d ≡ 10 ^ t [MOD A1] := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h : d ≤ 216
    · exact ⟨d, hd, h, rfl⟩
    · obtain ⟨t, ht1, ht2, hpow⟩ := ih (d - 216) (by omega) (by omega)
      refine ⟨t, ht1, ht2, ?_⟩
      have := pow_add_216 (d - 216) (by omega)
      rw [show d - 216 + 216 = d by omega] at this
      exact this.trans hpow

def crit1 (B : ℕ) : Bool :=
  (List.range' 1 216).all fun t => (List.range 10).all fun c =>
    P1.any fun p => (B * 10 ^ t + c) % p == 0

def crit2 (B : ℕ) : Bool :=
  (List.range 10).all fun c => c == 3 || P1.any fun p => (B - 3 + c) % p == 0

theorem x_mod (A B m p : ℕ) (hp : p ∣ A) : A * m + B ≡ B [MOD p] := by
  have : A * m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hp m)
  simpa using this.add_right B

/-- `[0,∞)`-translated unit sensitivity of `A m + B`, from Criteria (1) and (2). -/
theorem tus_gen (A B : ℕ) (hA1 : A1 ∣ A) (hA10 : A % 10 = 0) (hB10 : B % 10 = 3)
    (hB : 10 ^ 15 < B) (h1 : crit1 B = true) (h2 : crit2 B = true) (m d : ℕ) :
    IsTranslatedUnitSensitive d (A * m + B) := by
  refine ⟨by omega, fun c hc hne => ?_⟩
  have hx10 : (A * m + B) % 10 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hA10, hB10]; simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ht : translate 0 c (A * m + B) = A * m + B - 3 + c := by
      simp only [translate, pow_zero, mul_one, hx10]
    have hc3 : c ≠ 3 := by intro h; subst h; apply hne; rw [ht]; omega
    have hcheck := List.all_eq_true.1 h2 c (List.mem_range.2 hc)
    simp only [Bool.or_eq_true, beq_iff_eq, hc3, false_or, List.any_eq_true] at hcheck
    obtain ⟨p, hp, hp0⟩ := hcheck
    obtain ⟨hpA, hp2, hp15⟩ := P1_facts p hp
    rw [ht]
    refine composite_of_dvd hp2 (by omega) ?_
    have h1 := x_mod A B m p (hpA.trans hA1)
    have hB3 : 3 ≤ B := by omega
    have hx3 : 3 ≤ A * m + B := by omega
    have h2' : A * m + B - 3 + c ≡ B - 3 + c [MOD p] := by
      have : A * m + B - 3 + 3 ≡ B - 3 + 3 [MOD p] := by
        rw [Nat.sub_add_cancel hx3, Nat.sub_add_cancel hB3]; exact h1
      exact (Nat.ModEq.add_right_cancel' 3 this).add_right c
    exact Nat.modEq_zero_iff_dvd.1 (h2'.trans (Nat.modEq_zero_iff_dvd.2
      (Nat.dvd_of_mod_eq_zero hp0)))
  · have ht : translate d c (A * m + B) = (A * m + B) * 10 ^ d + c := by
      have : (A * m + B) * 10 ^ d % 10 = 0 :=
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (dvd_pow_self 10 (by omega)) _)
      simp only [translate, this, Nat.sub_zero]
    obtain ⟨t, ht1, ht2, hpow⟩ := pow_reduce d hd
    have hcheck := List.all_eq_true.1 h1 t (List.mem_range'_1.2 ⟨ht1, by omega⟩)
    have hcheck2 := List.all_eq_true.1 hcheck c (List.mem_range.2 hc)
    simp only [List.any_eq_true, beq_iff_eq] at hcheck2
    obtain ⟨p, hp, hp0⟩ := hcheck2
    obtain ⟨hpA, hp2, hp15⟩ := P1_facts p hp
    rw [ht]
    have hbig : p < (A * m + B) * 10 ^ d + c := by
      have : B ≤ (A * m + B) * 10 ^ d := le_trans (Nat.le_add_left B (A * m))
        (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    refine composite_of_dvd hp2 hbig ?_
    have h1' : (A * m + B) * 10 ^ d + c ≡ B * 10 ^ t + c [MOD p] :=
      ((x_mod A B m p (hpA.trans hA1)).mul (hpow.of_dvd hpA)).add_right c
    exact Nat.modEq_zero_iff_dvd.1 (h1'.trans (Nat.modEq_zero_iff_dvd.2
      (Nat.dvd_of_mod_eq_zero hp0)))

/-! ### Base-2 coverings -/

theorem pow_period {U m : ℕ} (h : 2 ^ U % m = 1 % m) (n : ℕ) : 2 ^ n ≡ 2 ^ (n % U) [MOD m] := by
  have h' : (2 ^ U) ^ (n / U) ≡ 1 ^ (n / U) [MOD m] := Nat.ModEq.pow _ h
  rw [one_pow] at h'
  have := h'.mul_right (2 ^ (n % U))
  rwa [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this

/-- Sierpiński table: for each `t < L`, some prime `p` of the list divides `B·2^t + 1`. -/
def critS (B L : ℕ) (Ps : List ℕ) : Bool :=
  (List.range L).all fun t => Ps.any fun p => (B * 2 ^ t + 1) % p == 0

/-- Riesel table: for each `t < L`, some prime `p` of the list has `B·2^t ≡ 1 (mod p)`. -/
def critR (B L : ℕ) (Ps : List ℕ) : Bool :=
  (List.range L).all fun t => Ps.any fun p => (B * 2 ^ t) % p == 1 % p

theorem sierp_gen (A B L : ℕ) (Ps : List ℕ) (hL : 0 < L)
    (hP : ∀ p ∈ Ps, p ∣ A ∧ 2 ≤ p ∧ p < B ∧ 2 ^ L % p = 1 % p)
    (hc : critS B L Ps = true) (m n : ℕ) : IsComposite ((A * m + B) * 2 ^ n + 1) := by
  have hcheck := List.all_eq_true.1 hc (n % L) (List.mem_range.2 (Nat.mod_lt _ hL))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hpA, hp2, hpB, hper⟩ := hP p hp
  have hbig : p < (A * m + B) * 2 ^ n + 1 := by
    have : B ≤ (A * m + B) * 2 ^ n := le_trans (Nat.le_add_left B (A * m))
      (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  refine composite_of_dvd hp2 hbig ?_
  have h1 : (A * m + B) * 2 ^ n + 1 ≡ B * 2 ^ (n % L) + 1 [MOD p] :=
    ((x_mod A B m p hpA).mul (pow_period hper n)).add_right 1
  exact Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hp0)))

theorem riesel_gen (A B L : ℕ) (Ps : List ℕ) (hL : 0 < L)
    (hP : ∀ p ∈ Ps, p ∣ A ∧ 2 ≤ p ∧ p + 1 < B ∧ 2 ^ L % p = 1 % p)
    (hc : critR B L Ps = true) (m n : ℕ) : IsComposite ((A * m + B) * 2 ^ n - 1) := by
  have hcheck := List.all_eq_true.1 hc (n % L) (List.mem_range.2 (Nat.mod_lt _ hL))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hpA, hp2, hpB, hper⟩ := hP p hp
  have hge : B ≤ (A * m + B) * 2 ^ n := le_trans (Nat.le_add_left B (A * m))
      (Nat.le_mul_of_pos_right _ (by positivity))
  refine composite_of_dvd hp2 (by omega) ?_
  have h1 : (A * m + B) * 2 ^ n ≡ B * 2 ^ (n % L) [MOD p] :=
    (x_mod A B m p hpA).mul (pow_period hper n)
  have h2 : (A * m + B) * 2 ^ n - 1 + 1 ≡ 0 + 1 [MOD p] := by
    rw [Nat.sub_add_cancel (by omega), zero_add]; exact h1.trans hp0
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' 1 h2)

theorem odd_AP (A B m : ℕ) (hA : 2 ∣ A) (hB : B % 2 = 1) : Odd (A * m + B) := by
  rw [Nat.odd_iff, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hA, hB]; simp

/-- Infinitely many primes `p = A m + B` with property `Q`, if every `A m + B` has `Q`. -/
theorem infinite_primes_AP (A B : ℕ) (Q : ℕ → Prop) (hA : A ≠ 0) (hcop : Nat.Coprime B A)
    (hQ : ∀ m, Q (A * m + B)) :
    {p : ℕ | p.Prime ∧ (∃ m : ℕ, p = A * m + B) ∧ Q p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hpgt, hpP, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq (a + B) hA hcop
  have hpB : B ≤ p := by omega
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hpB).1 hpmod.symm
  have hp : p = A * m + B := by omega
  exact ⟨p, ⟨hpP, ⟨m, hp⟩, hp ▸ hQ m⟩, by omega⟩

end LP

open LP

namespace LPcert

theorem dvd_or {q a b : ℕ} (hq : q.Prime) (h : q ∣ a * b) : q ∣ a ∨ q ∣ b :=
  (Nat.Prime.dvd_mul hq).1 h

theorem eq_of_dvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ∣ r) : q = r :=
  (Nat.prime_dvd_prime_iff_eq hq hr).1 h

set_option maxRecDepth 20000 in
theorem prime_2353528976948457254887931 : Nat.Prime 2353528976948457254887931 := by
  refine lucas_primality _ (6 : ZMod 2353528976948457254887931) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 2353528976948457254887931 - 1 = 2 * (5 * (11 * (43 * (64217 * (21276841 * (364167553)))))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p43 : Nat.Prime 43 := by norm_num
  have p64217 : Nat.Prime 64217 := by norm_num
  have p21276841 : Nat.Prime 21276841 := by norm_num
  have p364167553 : Nat.Prime 364167553 := by norm_num
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p5 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p11 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p43 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p64217 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p21276841 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p364167553 h]; norm_num; reduce_mod_char; decide

set_option maxRecDepth 20000 in
theorem prime_47065391393 : Nat.Prime 47065391393 := by
  refine lucas_primality _ (3 : ZMod 47065391393) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 47065391393 - 1 = 2 * (2 * (2 * (2 * (2 * (31 * (79 * (600569))))))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p31 : Nat.Prime 31 := by norm_num
  have p79 : Nat.Prime 79 := by norm_num
  have p600569 : Nat.Prime 600569 := by norm_num
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p31 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p79 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p600569 h]; norm_num; reduce_mod_char; decide

set_option maxRecDepth 20000 in
theorem prime_94130782787 : Nat.Prime 94130782787 := by
  refine lucas_primality _ (2 : ZMod 94130782787) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 94130782787 - 1 = 2 * (47065391393) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p47065391393 : Nat.Prime 47065391393 := prime_47065391393
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p47065391393 h]; norm_num; reduce_mod_char; decide

set_option maxRecDepth 20000 in
theorem prime_6947604815942897 : Nat.Prime 6947604815942897 := by
  refine lucas_primality _ (5 : ZMod 6947604815942897) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 6947604815942897 - 1 = 2 * (2 * (2 * (2 * (7 * (659 * (94130782787)))))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p659 : Nat.Prime 659 := by norm_num
  have p94130782787 : Nat.Prime 94130782787 := prime_94130782787
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p7 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p659 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p94130782787 h]; norm_num; reduce_mod_char; decide

set_option maxRecDepth 20000 in
theorem prime_3134814241073592081656370211 : Nat.Prime 3134814241073592081656370211 := by
  refine lucas_primality _ (11 : ZMod 3134814241073592081656370211) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 3134814241073592081656370211 - 1 = 2 * (3 * (5 * (103 * (146021977 * (6947604815942897))))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p103 : Nat.Prime 103 := by norm_num
  have p146021977 : Nat.Prime 146021977 := by norm_num
  have p6947604815942897 : Nat.Prime 6947604815942897 := prime_6947604815942897
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p3 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p5 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p103 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p146021977 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p6947604815942897 h]; norm_num; reduce_mod_char; decide

set_option maxRecDepth 20000 in
theorem prime_2401267708662371534548779581627 : Nat.Prime 2401267708662371534548779581627 := by
  refine lucas_primality _ (2 : ZMod 2401267708662371534548779581627) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 2401267708662371534548779581627 - 1 = 2 * (383 * (3134814241073592081656370211)) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p383 : Nat.Prime 383 := by norm_num
  have p3134814241073592081656370211 : Nat.Prime 3134814241073592081656370211 := prime_3134814241073592081656370211
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p383 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p3134814241073592081656370211 h]; norm_num; reduce_mod_char; decide

set_option maxRecDepth 20000 in
theorem prime_41459060189171787548442999328384678040412832671445258454633 : Nat.Prime 41459060189171787548442999328384678040412832671445258454633 := by
  refine lucas_primality _ (3 : ZMod 41459060189171787548442999328384678040412832671445258454633) (by norm_num; reduce_mod_char) ?_
  intro q hq hdvd
  have hfac : 41459060189171787548442999328384678040412832671445258454633 - 1 = 2 * (2 * (2 * (7 * (131 * (2353528976948457254887931 * (2401267708662371534548779581627)))))) := by norm_num
  rw [hfac] at hdvd
  have p2 : Nat.Prime 2 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p131 : Nat.Prime 131 := by norm_num
  have p2353528976948457254887931 : Nat.Prime 2353528976948457254887931 := prime_2353528976948457254887931
  have p2401267708662371534548779581627 : Nat.Prime 2401267708662371534548779581627 := prime_2401267708662371534548779581627
  rcases dvd_or hq hdvd with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p7 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p131 h]; norm_num; reduce_mod_char; decide
  rcases dvd_or hq h with h | h
  · rw [eq_of_dvd_prime hq p2353528976948457254887931 h]; norm_num; reduce_mod_char; decide
  · rw [eq_of_dvd_prime hq p2401267708662371534548779581627 h]; norm_num; reduce_mod_char; decide

end LPcert


set_option maxRecDepth 200000 in
set_option exponentiation.threshold 2000 in
theorem solution :
    Nat.Prime 41459060189171787548442999328384678040412832671445258454633 ∧
      ∀ d : ℕ, IsTranslatedUnitSensitive d 41459060189171787548442999328384678040412832671445258454633 := by
  refine ⟨LPcert.prime_41459060189171787548442999328384678040412832671445258454633, fun d => ?_⟩
  have h := tus_gen A1 41459060189171787548442999328384678040412832671445258454633 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) 0 d
  simpa using h
