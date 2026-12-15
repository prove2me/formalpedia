-- Prove2me | solution 1 for R36Paper.Prove2Me.remainder_edges_le_six
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-15T13:01:12.306664+00:00
-- url     : https://prove2.me/submissions/fb97860a-61bd-4580-8654-ecaff3ff8f8b

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_97.hex_a9.Def_R36Paper_Prove2Me_singletonCount
import Mathlib.Tactic

set_option autoImplicit false

open Finset
open scoped BigOperators

open R36Paper.Prove2Me

lemma x_demand (p q r e : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hbudget : p + q + r + e = 5) :
    r + e ≤ singletonCount p q + 1 := by
  unfold singletonCount
  split_ifs <;> omega

open R36Paper.Prove2Me

theorem solution {W : Type*} (L : Finset W)
    (hL : L.card = 7) (p q r e : W → ℕ) (E : ℕ)
    (hp : ∀ s ∈ L, 1 ≤ p s) (hq : ∀ s ∈ L, 1 ≤ q s)
    (hbudget : ∀ s ∈ L, p s + q s + r s + e s = 5)
    (hcapacity : ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8)
    (hroot : ∑ s ∈ L, e s = 3)
    (hhandshake : ∑ s ∈ L, r s = 2 * E) : E ≤ 6 := by
  have hsum : (∑ s ∈ L, (r s + e s)) ≤ ∑ s ∈ L, (singletonCount (p s) (q s) + 1) :=
    sum_le_sum (fun s hs => x_demand (p s) (q s) (r s) (e s) (hp s hs) (hq s hs) (hbudget s hs))
  rw [sum_add_distrib, sum_add_distrib, hroot, hhandshake] at hsum
  have hones : (∑ _s ∈ L, (1 : ℕ)) = 7 := by
    simp [hL]
  rw [hones] at hsum
  omega
