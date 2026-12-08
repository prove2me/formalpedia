-- Prove2me | solution 1 for collatz_mod6561_deep_1640_reaches_from_smaller_6014
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:04:54.430276+00:00
-- url     : https://prove2.me/submissions/e9cb9dcc-5b8d-49ca-8391-4b362457409f

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

private def trace (steps slope offset : ℕ) : Option (ℕ×ℕ) :=
  match steps with
  | 0 => some (slope,offset)
  | steps+1 =>
    if slope%2 ≠ 0 then none
    else if offset%2 = 0 then trace steps (slope/2) (offset/2)
    else trace steps (3*slope) (3*offset+1)

private theorem trace_sound (steps slope offset a b q : ℕ)
    (he : trace steps slope offset = some (a,b)) :
    collatzStep^[steps] (slope*q+offset) = a*q+b := by
  induction steps generalizing slope offset with
  | zero =>
    have hs : slope=a ∧ offset=b := by simpa [trace] using he
    simp [hs.1,hs.2]
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    simp only [trace] at he
    by_cases hs : slope%2=0
    · rw [if_neg (by omega : ¬ slope%2≠0)] at he
      have hA : 2*(slope/2)=slope := by omega
      have hprod : slope*q=2*((slope/2)*q) := by rw [←mul_assoc,hA]
      by_cases ho : offset%2=0
      · rw [if_pos ho] at he
        have hB : 2*(offset/2)=offset := by omega
        have htotal : slope*q+offset=2*((slope/2)*q+offset/2) := by
          rw [Nat.mul_add,←mul_assoc,hA,hB]
        have hout : collatzStep (slope*q+offset)=(slope/2)*q+offset/2 := by
          rw [htotal,collatzStep,if_pos (Nat.even_iff.mpr (by omega))]
          omega
        rw [hout]
        exact ih _ _ he
      · rw [if_neg ho] at he
        have hout : collatzStep (slope*q+offset)=(3*slope)*q+(3*offset+1) := by
          rw [collatzStep,if_neg (by rw [Nat.even_iff,hprod]; omega)]
          ring
        rw [hout]
        exact ih _ _ he
    · simp [hs] at he


private theorem quotient_mod_four (a n q : ℕ) (ha : a%4=3) (h : 4*n+1=a*q) :
    q%4=3 := by
  have one : (4*n+1)%4=1 := by omega
  rw [h,Nat.mul_mod,ha] at one
  omega

private theorem three_pow_31_mod_four : (3:ℕ)^31%4=3 := by
  have hs : 3^2 ≡ 1 [MOD 4] := by decide
  have hv := (hs.pow 15).mul_right 3
  rw [←pow_mul,←pow_succ] at hv
  exact hv

theorem solution (n : ℕ) (h : 3^31∣4*n+1) :
    ∃ k : ℕ, 0<k ∧ k<n ∧ k%6561=6014 ∧ collatzStep^[59] k=n := by
  obtain ⟨q,hq⟩ := h
  have hqMod : q%4=3 := quotient_mod_four (3^31) n q three_pow_31_mod_four hq
  let p := q/4
  have hqEq : q=4*p+3 := by
    rw [←hqMod,Nat.add_comm]
    exact (Nat.mod_add_div q 4).symm
  have hn : n=617673396283947*p+463255047212960 := by
    rw [hqEq,show (3:ℕ)^31=617673396283947 by decide] at hq
    have hm : 617673396283947*(4*p+3)=4*(617673396283947*p+463255047212960)+1 := by
      rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (617673396283947:ℕ) 4,Nat.mul_assoc,
        show (617673396283947:ℕ)*3=4*463255047212960+1 by decide,←Nat.add_assoc,←Nat.mul_add]
    rw [hm] at hq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (Nat.add_right_cancel hq)
  let k := 450868486864896*p+338151365148125
  have hmem : k%6561=6014 := by
    dsimp [k]
    rw [Nat.add_mod,Nat.mul_mod,show (450868486864896:ℕ)%6561=0 by decide,
      show (338151365148125:ℕ)%6561=6014 by decide]
    simp
  have hkp : 0<k := Nat.add_pos_right _ (by decide : 0<338151365148125)
  have hlt : k<n := by
    rw [hn]
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right p (by decide : 450868486864896≤617673396283947))
      (by decide)
  refine ⟨k,hkp,hlt,hmem,?_⟩
  have ht : trace 59 450868486864896 338151365148125 =
      some (617673396283947,463255047212960) := by decide
  rw [show k=450868486864896*p+338151365148125 by rfl,
    trace_sound 59 450868486864896 338151365148125 617673396283947 463255047212960 p ht,
    ←hn]
