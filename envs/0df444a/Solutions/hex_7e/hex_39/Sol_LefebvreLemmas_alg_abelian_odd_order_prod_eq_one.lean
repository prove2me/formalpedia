-- Prove2me | solution 1 for LefebvreLemmas.alg_abelian_odd_order_prod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:50.63404+00:00
-- url     : https://prove2.me/submissions/53387e98-90a2-4580-8a10-15389559010d

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [CommGroup G] [Fintype G] (hG : Odd (Fintype.card G)) : ∏ x : G, x = 1 := by
  have hinv : (∏ x : G, x)⁻¹ = ∏ x : G, x := by
    rw [← Finset.prod_inv_distrib]
    exact Fintype.prod_bijective (fun x => x⁻¹) inv_involutive.bijective _ _ (fun _ => rfl)
  have h2 : (∏ x : G, x) ^ 2 = 1 := by
    rw [sq]; nth_rewrite 1 [← hinv]; exact inv_mul_cancel _
  have d1 : orderOf (∏ x : G, x) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  have d2 : orderOf (∏ x : G, x) ∣ Fintype.card G := orderOf_dvd_card
  have d3 := Nat.dvd_gcd d1 d2
  rw [show Nat.gcd 2 (Fintype.card G) = 1 from Nat.coprime_two_left.mpr hG, Nat.dvd_one,
    orderOf_eq_one_iff] at d3
  exact d3
