-- Prove2me | solution 1 for ThreeSumFuture.cartesian_grid_saturates_residue_caps
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:39:31.814491+00:00
-- url     : https://prove2.me/submissions/c0a62b2c-3e38-42cb-bb4e-312317aa6e98

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (k q m z h : ℕ) (hk : 0 < k) (hq : 0 < q) (hm : 0 < m)
    (hcop : q.Coprime m) (hspace : m * h ≤ k * k) :
    ∃ f : Fin h ↪ ℕ, ∀ t,
      (∃ i < k, ∃ j < k, f t = q * (k*i) + q*j) ∧ f t ≡ z [MOD m] := by
  let c := Nat.chineseRemainder hcop 0 z
  have hdiv : q ∣ c.val := Nat.modEq_zero_iff_dvd.mp c.property.1
  obtain ⟨r, hr⟩ := hdiv
  have hsmall : c.val < q*m := Nat.chineseRemainder_lt_mul hcop 0 z hq.ne' hm.ne'
  have hrm : r < m := by
    by_contra! h
    rw [hr] at hsmall
    exact (not_lt_of_ge (Nat.mul_le_mul_left q h)) hsmall
  let f (t : Fin h) := q * (r + m*t.val)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro a b hab
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hm
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hq hab))
  · intro t
    let u := r + m*t.val
    have hu : u < k*k := calc
      u < m + m*t.val := Nat.add_lt_add_right hrm _
      _ = m*(t.val+1) := by ring
      _ ≤ m*h := Nat.mul_le_mul_left m t.isLt
      _ ≤ k*k := hspace
    constructor
    · refine ⟨u/k, (Nat.div_lt_iff_lt_mul hk).mpr hu, u%k, Nat.mod_lt _ hk, ?_⟩
      change q*u = q*(k*(u/k)) + q*(u%k)
      rw [← Nat.mul_add, Nat.div_add_mod]
    · change q*(r+m*t.val) ≡ z [MOD m]
      rw [show q*(r+m*t.val) = q*r + (q*t.val)*m by ring]
      apply Nat.add_mul_modulus_modEq_iff.mpr
      rw [← hr]
      exact c.property.2
