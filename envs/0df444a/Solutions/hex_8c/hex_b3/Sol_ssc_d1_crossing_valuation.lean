-- Prove2me | solution 1 for ssc_d1_crossing_valuation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:34.832499+00:00
-- url     : https://prove2.me/submissions/71500995-4773-480c-abe1-cb212326be37

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
private theorem splitOdd (s : ℤ) (nonzero : s≠0) :
    ∃ d : ℤ, Odd d ∧ s=2^(padicValInt 2 s)*d := by
  obtain ⟨d,eq⟩ := padicValInt_dvd (p:=2) s
  refine ⟨d,?_,eq⟩
  by_contra wrong
  have dd : d=2*(d/2) := by
    by_contra e
    apply wrong
    exact ⟨d/2,by omega⟩
  have multiple : (2:ℤ)^(padicValInt 2 s+1)∣s := by
    refine ⟨d/2,?_⟩
    calc
      s = 2^(padicValInt 2 s)*d := eq
      _ = _ := by rw [pow_succ]; linear_combination 2^(padicValInt 2 s)*dd
  have impossible := (padicValInt_dvd_iff (p:=2) _ s).mp multiple
  omega

theorem solution (t : ℤ) (active : t≠0) (x y₀ : ℕ)
    (equalBit : x.testBit (padicValInt 2 t) = y₀.testBit (padicValInt 2 t)) :
    let h := t-(y₀:ℤ)+x
    h≠0 ∧ ∃ d : ℤ, Odd d ∧ h=2^(padicValInt 2 h)*d ∧ padicValInt 2 h ≤ padicValInt 2 t := by
  dsimp only
  let i := padicValInt 2 t
  let h := t-(y₀:ℤ)+x
  obtain ⟨w,⟨u,wu⟩,tw⟩ := splitOdd t active
  have rep : t=2^i+2^(i+1)*u := by
    calc
      t=2^i*w := tw
      _ = _ := by rw [wu,pow_succ]; ring
  have nondiv : ¬(2:ℤ)^(i+1) ∣ h := by
    rintro ⟨k,hk⟩
    have congr : (y₀:ℤ) ≡ (2^i+(x:ℤ)) [ZMOD ((2:ℤ)^(i+1))] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨k-u,?_⟩
      dsimp only [h] at hk
      linear_combination hk - rep
    have cast : (y₀:ℤ) ≡ ((2^i+x:ℕ):ℤ) [ZMOD ((2^(i+1):ℕ):ℤ)] := by simpa using congr
    have natEquiv := Int.natCast_modEq_iff.mp cast
    have read := congrArg (fun a : ℕ => a.testBit i) natEquiv
    simp only [Nat.testBit_mod_two_pow,Nat.lt_succ_self,decide_true,Bool.true_and,
      Nat.testBit_two_pow_add_eq] at read
    change x.testBit i = y₀.testBit i at equalBit
    rw [←equalBit] at read
    have never (b : Bool) : b ≠ !b := by cases b <;> decide
    exact never (x.testBit i) read
  have valuation := (padicValInt_dvd_iff (p:=2) (i+1) h).not.mp nondiv
  have nonzero : h≠0 := fun eq => valuation (Or.inl eq)
  obtain ⟨d,odd,decomp⟩ := splitOdd h nonzero
  exact ⟨nonzero,d,odd,decomp,by change padicValInt 2 h ≤ i; by_contra! le; exact valuation (Or.inr le)⟩
