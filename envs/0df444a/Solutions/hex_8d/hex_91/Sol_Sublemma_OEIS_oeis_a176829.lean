-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a176829
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:22.667996+00:00
-- url     : https://prove2.me/submissions/626a304d-103c-4140-b5a3-4036935649c9

import Mathlib
import Definitions.hex_20.hex_e9.Def_Sublemma_Rem_oeis_a176829

set_option autoImplicit false

open Problem

open PowerSeries Problem
namespace OMA.Q
theorem L (n) : (aList n).length = n+1:= by
  induction n using Nat.twoStepInduction with
  | more n _ h => rw [aList, List.length_append, h]; rfl
  | _ => rfl
theorem G (n k) (hk : k≤n) : (aList n).getD k 0 = a k:= by
  induction n using Nat.twoStepInduction with
  | zero => obtain rfl : k = 0:= by omega
            rfl
  | one => interval_cases k <;> rfl
  | more n _ h =>
    by_cases e : k = n+2
    · subst k; rfl
    rw [aList, List.getD_append _ _ _ _ (by rw [L]; omega)]; exact h (by omega)
theorem C2 (n : ℕ) : a (n+2) = (∑ i ∈ Finset.range (n+2), a i*a (n+1-i))+((n : ℤ)+1):= by
  unfold a
  rw [aList, List.getD_append_right _ _ _ _ (by rw [L]), L, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_range] at hi; rw [G _ _ (by omega), G _ _ (by omega)]; rfl
def A : ℤ⟦X⟧ := mk a
def E : ℤ⟦X⟧ := mk fun n => if n = 0 then 1 else 1*(n : ℤ)+(-1)
def O : ℤ⟦X⟧ := mk fun _ => 1
theorem FS : (1-X)^2*E = 1-2*X+2*X^2:= by
  have h1 : (1-X)*O = 1:= by
    ext (_|n) <;> simp [sub_mul, O, coeff_zero_eq_constantCoeff_apply, coeff_succ_X_mul, coeff_one]
  have hs : (1-X)*E = 1+C (-1)*X+C 1*(X^2*O):= by
    ext n
    rcases n with _ | (_ | n)
    · norm_num [E, O, sub_mul, coeff_zero_eq_constantCoeff_apply]
    · simp only [sub_mul, one_mul, map_sub, map_add, coeff_C_mul, coeff_X, coeff_succ_X_mul,
        coeff_X_pow_mul', E, coeff_mk, coeff_one]
      norm_num
    · simp only [sub_mul, one_mul, map_sub, map_add, coeff_C_mul, coeff_X, coeff_succ_X_mul,
        coeff_X_pow_mul', E, coeff_mk, coeff_one, O]
      simp only [if_neg (by omega : n+2≠1), Nat.succ_ne_zero, if_pos (by omega : 2≤n+2),
        Nat.cast_succ, mul_zero, add_zero]
      simp
  rw [show C (-1) = (-1:ℤ⟦X⟧) by simp, show C 1 = (1:ℤ⟦X⟧) by simp] at hs
  linear_combination (1-X)*hs+X^2*h1
theorem SE : A = (2:ℤ⟦X⟧)*X+X*A^2+E:= by
  ext n
  rcases n with _ | (_ | n)
  · norm_num [A, E, show a 0 = 1 by decide, coeff_zero_eq_constantCoeff_apply]
  · rw [show (2:ℤ⟦X⟧) = C 2 by simp]
    simp only [map_add, coeff_C_mul, coeff_X, coeff_succ_X_mul, A, E, coeff_mk, show a 1 = 3 by decide]
    norm_num [coeff_zero_eq_constantCoeff_apply, show a 0 = 1 by decide]
  · simp only [map_add, A, E, coeff_mk]
    rw [show (2:ℤ⟦X⟧) = C 2 by simp, coeff_C_mul, coeff_X, if_neg (by omega), mul_zero, zero_add,
      coeff_succ_X_mul, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk, if_neg (by omega : n+2≠0), Nat.cast_succ]
    convert C2 n using 1 <;> ring
theorem D :
    (1-7*X+7*X^2+7*X^3-16*X^4+8*X^5)*(d⁄dX ℤ (X*A)) +
      (2*X+2*X^2-12*X^3+20*X^4-8*X^5)*A = 1+X-6*X^2+10*X^3-4*X^4:= by
  let P : ℤ⟦X⟧ := 1-X
  let B : ℤ⟦X⟧ := 1-2*X*A
  let D : ℤ⟦X⟧ := 1-6*X+X^2+8*X^3-8*X^4
  let U : ℤ⟦X⟧ := 1+X-6*X^2+10*X^3-4*X^4
  let F : ℤ⟦X⟧ := d⁄dX ℤ (X*A)
  have hD : P^2*B^2 = D:= by
    linear_combination -4*X*(1-X)^2*SE-4*X*FS
  have hb : d⁄dX ℤ B = -2*F:= by
    dsimp [B,F]
    rw [show 2*X*A = 2*(X*A) by ring, map_sub, derivative_one, Derivation.leibniz]
    simp [smul_eq_mul, show d⁄dX ℤ (2:ℤ⟦X⟧) = 0 from Derivation.map_natCast _ 2]
  have hdB : (-2*P)*B^2-4*P^2*B*F = d⁄dX ℤ D:= by
    have hh := congrArg (d⁄dX ℤ ·) hD
    rw [Derivation.leibniz, derivative_pow, derivative_pow, hb] at hh
    simp only [smul_eq_mul, P, map_sub, derivative_one, derivative_X] at hh
    linear_combination hh
  have hdD : P*(d⁄dX ℤ D)+2*D = -4*U:= by
    simp [P, D, U, Derivation.leibniz, smul_eq_mul, show d⁄dX ℤ (6:ℤ⟦X⟧) = 0 from Derivation.map_natCast _ 6,
      show d⁄dX ℤ (8:ℤ⟦X⟧) = 0 from Derivation.map_natCast _ 8]
    ring
  have hK : (4:ℤ⟦X⟧)*(P^3*B*F-U) = 0:= by linear_combination -P*hdB-2*hD-hdD
  have hK' : P^3*B*F = U := sub_eq_zero.mp ((mul_eq_zero.mp hK).resolve_left fun h => by
    have c := congrArg (constantCoeff (R:=ℤ)) h
    rw [show constantCoeff (4:ℤ⟦X⟧) = 4 from map_natCast _ 4, map_zero] at c; omega)
  calc
    _ = (D*P)*F+(2*X*U)*A:= by dsimp [D,P,F,U]; ring
    _ = _:= by rw [show (D*P)*F = U*B by linear_combination B*hK'-P*F*hD]; dsimp [B,U]; ring
end OMA.Q
open OMA.Q in
theorem solution :
    ∀ n : ℕ, 5 ≤ n →
      ((n : ℤ) + 1) * a n
      + (-7 * (n : ℤ) + 2) * a (n - 1)
      + (7 * (n : ℤ) - 5) * a (n - 2)
      + (7 * (n : ℤ) - 26) * a (n - 3)
      + 4 * (-4 * (n : ℤ) + 17) * a (n - 4)
      + 8 * ((n : ℤ) - 5) * a (n - 5) = 0 := by
  intro n hn
  have hj (j : ℕ) (hj' : j≤n) (f:ℤ⟦X⟧) : coeff n (X^j*f) = coeff (n-j) f:= by
    simp [coeff_X_pow_mul', hj']
  have hX (f:ℤ⟦X⟧) : coeff n (X*f) = coeff (n-1) f:= by simpa using hj 1 (by omega) f
  have hc (m : ℕ) : coeff m (d⁄dX ℤ (X*A)) = (a m : ℤ)*(m+1):= by
    simp only [coeff_derivative, coeff_succ_X_mul, A, coeff_mk]
  have h := congrArg (coeff (R:=ℤ) n) D
  rw [show (2:ℤ⟦X⟧) = C 2 by simp, show (4:ℤ⟦X⟧) = C 4 by simp,
    show (6:ℤ⟦X⟧) = C 6 by simp, show (7:ℤ⟦X⟧) = C 7 by simp,
    show (8:ℤ⟦X⟧) = C 8 by simp, show (10:ℤ⟦X⟧) = C 10 by simp,
    show (12:ℤ⟦X⟧) = C 12 by simp, show (16:ℤ⟦X⟧) = C 16 by simp,
    show (20:ℤ⟦X⟧) = C 20 by simp] at h
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, hX,
    hj 2 (by omega), hj 3 (by omega), hj 4 (by omega), hj 5 hn, coeff_one, coeff_X,
    coeff_X_pow, if_neg (by omega : n≠0), if_neg (by omega : n≠1), if_neg (by omega : n≠2),
    if_neg (by omega : n≠3), if_neg (by omega : n≠4), hc, mul_zero, add_zero, sub_zero] at h
  simp only [A, coeff_mk] at h
  push_cast [Nat.cast_sub (by omega : 1≤n), Nat.cast_sub (by omega : 2≤n),
    Nat.cast_sub (by omega : 3≤n), Nat.cast_sub (by omega : 4≤n), Nat.cast_sub hn] at h
  linear_combination h
