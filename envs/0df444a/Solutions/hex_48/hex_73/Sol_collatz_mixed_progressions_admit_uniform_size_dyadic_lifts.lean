-- Prove2me | solution 1 for collatz_mixed_progressions_admit_uniform_size_dyadic_lifts
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:22:10.180552+00:00
-- url     : https://prove2.me/submissions/73e10568-e559-4324-a0b2-f840527ce07b

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.ZMod.UnitsCyclic

set_option autoImplicit false

private theorem orderOf_two_mod_three_pow (a : ℕ) :
    orderOf (2 : ZMod (3 ^ (a+1))) = 2 * 3 ^ a := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnegOne : orderOf (-1 : ZMod (3 ^ (a+1))) = 2 := by
    apply orderOf_eq_prime (by simp)
    intro he
    have hz : (2 : ZMod (3 ^ (a+1))) = 0 := by
      calc
        2 = 1 + 1 := by ring
        _ = (-1 : ZMod (3 ^ (a+1))) + 1 :=
          congrArg (fun x : ZMod (3 ^ (a+1)) => x + 1) he.symm
        _ = 0 := neg_add_cancel (1 : ZMod (3 ^ (a+1)))
    have hd : 3 ^ (a+1) ∣ 2 := Nat.modEq_zero_iff_dvd.mp
      ((ZMod.natCast_eq_natCast_iff 2 0 (3 ^ (a+1))).mp (by simpa using hz))
    have hlt : 2 < 3 ^ (a+1) := calc
      2 < 3 ^ 1 := by decide
      _ ≤ 3 ^ (a+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hlt) hd
  have hnegTwo : orderOf (-2 : ZMod (3 ^ (a+1))) = 3 ^ a := by
    convert ZMod.orderOf_one_add_mul_prime
      Nat.prime_three (by decide) (-1) (by norm_num) a using 1
    norm_num
  have hm := (Commute.all (-1 : ZMod (3 ^ (a+1))) (-2)).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [hnegOne, hnegTwo]; exact (by decide : Nat.Coprime 2 3).pow_right a)
  rw [hnegOne, hnegTwo] at hm
  simpa using hm

private theorem bounded_powers_two_mod_three_power (a y M : ℕ) (hy : ¬ 3 ∣ y) :
    ∃ m : ℕ, M ≤ m ∧ m ≤ (2*3^a)*(M+1) ∧ Nat.ModEq (3^a) (2^m) y := by
  cases a with
  | zero => exact ⟨M, le_rfl, by simp; omega, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ a =>
    let modulus := 3 ^ (a+1)
    let _ : NeZero modulus := ⟨by dsimp [modulus]; positivity⟩
    let u : (ZMod modulus)ˣ :=
      ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right (a+1))
    let v : (ZMod modulus)ˣ :=
      ZMod.unitOfCoprime y ((Nat.prime_three.coprime_iff_not_dvd.mpr hy).symm.pow_right (a+1))
    have hord : orderOf u = 2*3^a := by
      rw [← orderOf_units]
      simpa [u, modulus] using orderOf_two_mod_three_pow a
    have hcard : Fintype.card (ZMod modulus)ˣ = orderOf u := by
      rw [ZMod.card_units_eq_totient, hord]
      dsimp [modulus]
      rw [Nat.totient_prime_pow_succ Nat.prime_three]
      omega
    let f : Fin (orderOf u) → (ZMod modulus)ˣ := fun j => u ^ (j : ℕ)
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun j k h => Fin.ext (pow_injOn_Iio_orderOf j.isLt k.isLt h), by simpa using hcard.symm⟩).2
    obtain ⟨j,hj⟩ := hsurj v
    change u ^ (j : ℕ) = v at hj
    refine ⟨j + orderOf u*M, ?_, ?_, ?_⟩
    · exact (Nat.le_mul_of_pos_left M (orderOf_pos u)).trans (Nat.le_add_left _ _)
    · calc
        (j:ℕ) + orderOf u*M ≤ orderOf u + orderOf u*M :=
          Nat.add_le_add_right j.isLt.le _
        _ = orderOf u*(M+1) := by ring
        _ ≤ (2*3^(a+1))*(M+1) := by
          rw [hord]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega)))
    · have hm : u ^ ((j : ℕ) + orderOf u*M) = v := by
        rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one, hj]
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa [u, v, modulus] using congrArg (fun x : (ZMod modulus)ˣ => (x : ZMod modulus)) hm

private theorem stepEven (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr h)]

private theorem stepOdd (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3*n+1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff, h]; decide)]

private def shortcut (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3*x+1) / 2

private def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, r => (if r % 2 = 0 then 0 else 1) + oddCount k (shortcut r)

private theorem shortcutAdd (r q : ℕ) :
    shortcut (r + 2*q) = shortcut r + (if r % 2 = 0 then 1 else 3)*q := by
  by_cases h : r % 2 = 0
  · have h' : (r+2*q) % 2 = 0 := by omega
    simp only [shortcut, if_pos h, if_pos h', one_mul]
    omega
  · have h' : (r+2*q) % 2 ≠ 0 := by omega
    simp only [shortcut, if_neg h, if_neg h']
    omega

private theorem shortcutProgression (k r q : ℕ) :
    shortcut^[k] (r + 2^k*q) = shortcut^[k] r + 3^(oddCount k r)*q := by
  induction k generalizing r q with
  | zero => simp [oddCount]
  | succ k ih =>
    let a := if r%2=0 then 1 else 3
    have hh : 2^(k+1)*q=2*(2^k*q) := by rw [pow_succ]; ring
    rw [Function.iterate_succ_apply, hh, shortcutAdd, Function.iterate_succ_apply]
    change shortcut^[k] (shortcut r + a*(2^k*q)) =
      shortcut^[k] (shortcut r) + 3^(oddCount (k+1) r)*q
    rw [show a*(2^k*q)=2^k*(a*q) by ring, ih, oddCount, pow_add]
    by_cases h : r%2=0
    · simp [a,h]
    · simp [a,h]
      ring

private theorem shortcutCoprimeOfOddOrCoprime (x : ℕ)
    (hx : x % 2 ≠ 0 ∨ ¬ 3 ∣ x) : ¬ 3 ∣ shortcut x := by
  intro hd
  by_cases h : x%2=0
  · have hnot := hx.resolve_left (not_not_intro h)
    rw [shortcut, if_pos h] at hd
    apply hnot
    obtain ⟨v,hv⟩ := hd
    exact ⟨2*v, by omega⟩
  · rw [shortcut, if_neg h] at hd
    obtain ⟨v,hv⟩ := hd
    omega

private theorem shortcutTailCoprime (k r : ℕ)
    (h : ¬ 3 ∣ r ∨ 0 < oddCount k r) : ¬ 3 ∣ shortcut^[k] r := by
  induction k generalizing r with
  | zero =>
    simpa [oddCount] using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    by_cases he : r%2=0
    · simp only [oddCount, if_pos he, zero_add] at h
      exact h.imp (fun hcop => shortcutCoprimeOfOddOrCoprime r (Or.inr hcop)) id
    · exact Or.inl (shortcutCoprimeOfOddOrCoprime r (Or.inl he))

private theorem ordinaryReachesShortcut (k r : ℕ) :
    ∃ t, collatzStep^[t] r = shortcut^[k] r := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    let x := shortcut^[k] r
    have hf : ∃ s, collatzStep^[s] x = shortcut x := by
      by_cases he : x%2=0
      · exact ⟨1, by rw [Function.iterate_one, stepEven _ he, shortcut, if_pos he]⟩
      · refine ⟨2, ?_⟩
        change collatzStep (collatzStep x) = shortcut x
        rw [stepOdd x (by omega), stepEven (3*x+1) (by omega), shortcut, if_neg he]
    obtain ⟨s,hs⟩ := hf
    refine ⟨s+t, ?_⟩
    rw [Function.iterate_add_apply, ht, Function.iterate_succ_apply']
    exact hs

private theorem doubledTargetReachesTarget (e target : ℕ) :
    collatzStep^[e] (2^e*target) = target := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ, show (2^e*2)*target = 2*(2^e*target) by ring,
      stepEven _ (by omega)]
    rw [show 2*(2^e*target)/2=2^e*target by omega]
    exact ih

private theorem boundedDoubledTargetMod (a y target M : ℕ)
    (hy : ¬ 3 ∣ y) (hunit : ¬ 3 ∣ target) :
    ∃ m : ℕ, M ≤ m ∧ m ≤ (2*3^a)*(2*3^a+M+1) ∧
      Nat.ModEq (3^a) (2^m*target) y := by
  obtain ⟨e,_,hE,he⟩ := bounded_powers_two_mod_three_power a target 0 hunit
  obtain ⟨s,hsB,hS,hsmod⟩ := bounded_powers_two_mod_three_power a y (e+M) hy
  let m := s-e
  have hem : m+e=s := by dsimp [m]; omega
  have hmB : M≤m := by dsimp [m]; omega
  have hsU : s ≤ (2*3^a)*(2*3^a+M+1) :=
    hS.trans (Nat.mul_le_mul_left _ (by rw [Nat.zero_add,Nat.mul_one] at hE; omega))
  refine ⟨m,hmB,(Nat.sub_le _ _).trans hsU,?_⟩
  apply (he.symm.mul_left (2^m)).trans
  rwa [←pow_add,hem]

private theorem mixedLiftWithOddStep (K B r N : ℕ) (ho : 0 < oddCount K r) :
    ∃ C : ℕ, 0<C ∧ ∀ z : ℕ, 0<z → ¬ 3 ∣ z →
      ∃ n e : ℕ, 0<n ∧ N≤n ∧ n≤C*z ∧ Nat.ModEq (2^K*3^B) n r ∧
        shortcut^[K] n = 2^e*z ∧ ∃ t : ℕ, collatzStep^[t] n=z := by
  let a := oddCount K r + B
  let y := shortcut^[K] r
  let M := y + 3^a*(N+1)
  let E := (2*3^a)*(2*3^a+M+1)
  let C := r + 2^(K+E)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro z hz hunit
  obtain ⟨m,hm,hmE,hmod⟩ := boundedDoubledTargetMod a y z M
    (shortcutTailCoprime K r (Or.inr ho)) hunit
  have hsize : M ≤ 2^m*z :=
    (hm.trans (Nat.lt_two_pow_self).le).trans (Nat.le_mul_of_pos_right _ hz)
  have hle : y ≤ 2^m*z := by dsimp [M] at hsize; omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have hsum : y+3^a*q=2^m*z := by omega
  have hqle : N+1 ≤ q := by
    apply Nat.le_of_mul_le_mul_left (c:=3^a) _ (by positivity)
    dsimp [M] at hsize
    omega
  let n := r + 2^K*(3^B*q)
  have hqn : q≤n := by
    have hq' : q ≤ 3^B*q := Nat.le_mul_of_pos_left q (by positivity)
    exact hq'.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos K)).trans (Nat.le_add_left _ _))
  have hcap : n ≤ C*z := by
    have hqsize : 3^B*q ≤ 2^m*z := by
      calc
        _ ≤ 3^a*q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega))
        _ ≤ y+3^a*q := Nat.le_add_left _ _
        _ = _ := hsum
    calc
      n ≤ r + 2^K*(2^m*z) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hqsize) _
      _ = r + (2^(K+m))*z := by rw [pow_add,mul_assoc]
      _ ≤ r*z + 2^(K+E)*z :=
        Nat.add_le_add (Nat.le_mul_of_pos_right r hz)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = C*z := by unfold C; rw [Nat.add_mul]
  have htarget : shortcut^[K] n = 2^m*z := by
    change shortcut^[K] (r + 2^K*(3^B*q)) = 2^m*z
    rw [shortcutProgression,←mul_assoc,←pow_add]
    exact hsum
  refine ⟨n,m,by omega,by omega,hcap,?_,htarget,?_⟩
  · show (r+2^K*(3^B*q))%(2^K*3^B)=r%(2^K*3^B)
    rw [←mul_assoc]
    simp [Nat.add_mod]
  · obtain ⟨t,ht⟩ := ordinaryReachesShortcut K n
    exact ⟨m+t,by rw [Function.iterate_add_apply,ht,htarget,doubledTargetReachesTarget]⟩

private theorem allEvenDvd (K r : ℕ) (h : oddCount K r = 0) : 2^K ∣ r := by
  induction K generalizing r with
  | zero => simp
  | succ k ih =>
    by_cases he : r % 2 = 0
    · have htail : oddCount k (r/2) = 0 := by simpa [oddCount,shortcut,he] using h
      have hdiv := ih (r/2) htail
      rw [pow_succ', show r = 2*(r/2) by omega]
      exact mul_dvd_mul_left 2 hdiv
    · simp [oddCount,he] at h

theorem solution (K B r N : ℕ) :
    let step : ℕ → ℕ := fun x => if x%2=0 then x/2 else (3*x+1)/2
    ∃ C : ℕ, 0<C ∧ ∀ z : ℕ, 0<z → ¬ 3 ∣ z →
      ∃ n e : ℕ, 0<n ∧ N≤n ∧ n≤C*z ∧ Nat.ModEq (2^K*3^B) n r ∧
        step^[K+1] n = 2^e*z ∧ ∃ t : ℕ, collatzStep^[t] n=z := by
  let M := 2^K*3^B
  have hdvd : M ∣ 2^(K+1)*3^B := mul_dvd_mul (pow_dvd_pow 2 (Nat.le_succ K)) dvd_rfl
  by_cases ho : 0 < oddCount (K+1) r
  · obtain ⟨C,hC,hLift⟩ := mixedLiftWithOddStep (K+1) B r N ho
    refine ⟨C,hC,?_⟩
    intro z hz hunit
    obtain ⟨n,e,hn,hN,hcap,hmod,hprefix,hreach⟩ := hLift z hz hunit
    exact ⟨n,e,hn,hN,hcap,hmod.of_dvd hdvd,hprefix,hreach⟩
  · let s := r+M
    have hr : 2^(K+1) ∣ r := allEvenDvd (K+1) r (by omega)
    have hs : 0 < oddCount (K+1) s := by
      by_contra! h
      have hds := allEvenDvd (K+1) s (by omega)
      have hd : 2^(K+1) ∣ M := (Nat.dvd_add_iff_right hr).mpr hds
      rw [pow_succ] at hd
      have hb : 2 ∣ 3^B := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos K) hd
      exact (Nat.not_even_iff_odd.mpr ((by decide : Odd (3:ℕ)).pow (n:=B)))
        (even_iff_two_dvd.mpr hb)
    have hsr : Nat.ModEq M s r := by
      show (r+M)%M=r%M
      simp
    obtain ⟨C,hC,hLift⟩ := mixedLiftWithOddStep (K+1) B s N hs
    refine ⟨C,hC,?_⟩
    intro z hz hunit
    obtain ⟨n,e,hn,hN,hcap,hmod,hprefix,hreach⟩ := hLift z hz hunit
    exact ⟨n,e,hn,hN,hcap,(hmod.of_dvd hdvd).trans hsr,hprefix,hreach⟩

