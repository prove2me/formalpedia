-- Prove2me | solution 1 for collatz_unit_reaches_by_dyadic_lift_in_27_mod32
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:03:54.150487+00:00
-- url     : https://prove2.me/submissions/0fa17f0e-44d9-426a-9e9c-0af918f1fc2b

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

set_option autoImplicit false

private theorem stepEven (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr h)]

private theorem stepOdd (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3*n+1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff, h]; decide)]

private theorem reducedPowerMod (y e m : ℕ) :
    (2^e*y)%m=(2^e*(y%m))%m := by
  rw [Nat.mul_mod, Nat.mul_mod (2^e) (y%m) m, Nat.mod_mod]

private theorem nineStepFrom27 (q : ℕ) : collatzStep^[9] (32*q+27) = 81*q+71 := by
  have h1 : collatzStep (32*q+27) = 96*q+82 := by rw [stepOdd _ (by omega)]; omega
  have h2 : collatzStep (96*q+82) = 48*q+41 := by rw [stepEven _ (by omega)]; omega
  have h3 : collatzStep (48*q+41) = 144*q+124 := by rw [stepOdd _ (by omega)]; omega
  have h4 : collatzStep (144*q+124) = 72*q+62 := by rw [stepEven _ (by omega)]; omega
  have h5 : collatzStep (72*q+62) = 36*q+31 := by rw [stepEven _ (by omega)]; omega
  have h6 : collatzStep (36*q+31) = 108*q+94 := by rw [stepOdd _ (by omega)]; omega
  have h7 : collatzStep (108*q+94) = 54*q+47 := by rw [stepEven _ (by omega)]; omega
  have h8 : collatzStep (54*q+47) = 162*q+142 := by rw [stepOdd _ (by omega)]; omega
  have h9 : collatzStep (162*q+142) = 81*q+71 := by rw [stepEven _ (by omega)]; omega
  change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep
    (collatzStep (collatzStep (collatzStep (32*q+27))))))))) = _
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem powersTable : ∀ y : Fin 81, y.val % 3 ≠ 0 →
    ∃ e : Fin 54, (2^e.val*y.val)%81=71 := by decide

/-- An explicit at-most-53-doubling inverse lift into the class 27 modulo 32. -/
theorem solution (y : ℕ) (hunit : ¬ 3 ∣ y) :
    ∃ x e : ℕ, 0 < x ∧ x % 32 = 27 ∧ x ≤ 2^52*y ∧ e ≤ 53 ∧
      collatzStep^[9] x = 2^e*y := by
  let r : Fin 81 := ⟨y%81,Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by
    change (y%81)%3≠0
    rw [Nat.mod_mod_of_dvd y (by decide : 3 ∣ 81)]
    exact fun hz => hunit (Nat.dvd_of_mod_eq_zero hz)
  obtain ⟨e,he⟩ := powersTable r hr
  have hres : (2^e.val*y)%81=71 := by
    rw [reducedPowerMod]
    exact he
  let q := (2^e.val*y)/81
  let x := 32*q+27
  have hdecomp : 81*q+71 = 2^e.val*y := by
    have h := Nat.mod_add_div (2^e.val*y) 81
    rw [hres] at h
    dsimp [q]
    omega
  have he53 : e.val ≤ 53 := by omega
  have hp : 32*2^e.val ≤ 81*(2:ℕ)^52 :=
    (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right Nat.zero_lt_two he53)).trans (by decide)
  have hxsize : x ≤ 2^52*y := by
    apply Nat.le_of_mul_le_mul_left (c:=81) _ (by decide)
    calc
      81*x ≤ 32*(2^e.val*y) := by dsimp [x]; omega
      _ = (32*2^e.val)*y := by rw [mul_assoc]
      _ ≤ (81*(2:ℕ)^52)*y := Nat.mul_le_mul_right y hp
      _ = 81*(2^52*y) := by rw [mul_assoc]
  exact ⟨x,e.val,by dsimp [x]; omega,by dsimp [x]; omega,hxsize,he53,
    (nineStepFrom27 q).trans hdecomp⟩
