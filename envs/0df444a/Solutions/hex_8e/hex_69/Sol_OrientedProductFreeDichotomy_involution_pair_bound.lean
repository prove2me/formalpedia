-- Prove2me | solution 1 for OrientedProductFreeDichotomy.involution_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:07:39.407942+00:00
-- url     : https://prove2.me/submissions/a83c6346-3fef-49e8-bc4e-7857f3036c72

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_9e.hex_33.Thm_OrientedProductFreeDichotomy_cardFin_bijection
import Theorems.hex_1b.hex_8e.Thm_OrientedProductFreeDichotomy_cardFin_four_disjoint_le
import Theorems.hex_11.hex_ec.Thm_OrientedProductFreeDichotomy_cardFin_singleton
import Theorems.hex_80.hex_9b.Thm_OrientedProductFreeDichotomy_pf_disjoint_translate

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (Gops : GroupOps (Fin n)) (S : Fin n → Bool)
    (hInvPF : IsInvPF Gops (fun x => S x = true)) :
    let I2 : Fin n → Bool := fun x => decide (x ≠ Gops.one) && decide (Gops.mul x x = Gops.one)
    2 * cardFin S + 1 + cardFin I2 ≤ n := by
  intro I2
  let Sinv : Fin n → Bool := fun x => S (Gops.inv x)
  let E1 : Fin n → Bool := fun x => decide (x = Gops.one)
  have hCardSinv : cardFin Sinv = cardFin S :=
    cardFin_bijection S Gops.inv Gops.inv (inv_inv Gops) (inv_inv Gops)
  have hCardE1 : cardFin E1 = 1 := cardFin_singleton Gops.one
  have h1S : ¬ (S Gops.one = true) := (pf_disjoint_translate Gops _ hInvPF.1).1
  have hS_Sinv : ∀ x, S x = true → Sinv x = false := by
    intro x hx
    cases hix : Sinv x
    · rfl
    · exact False.elim (hInvPF.2 x hx hix)
  have hS_E1 : ∀ x, S x = true → E1 x = false := by
    intro x hx
    dsimp [E1]
    by_cases hxe : x = Gops.one
    · subst hxe; exact False.elim (h1S hx)
    · exact decide_eq_false hxe
  have hS_I2 : ∀ x, S x = true → I2 x = false := by
    intro x hx
    dsimp [I2]
    by_cases hx2 : Gops.mul x x = Gops.one
    · have hinv : Gops.inv x = x := inv_eq_of_mul_eq_one Gops hx2
      have hno := hInvPF.2 x hx
      rw [hinv] at hno
      exact False.elim (hno hx)
    · rw [decide_eq_false hx2, Bool.and_false]
  have hSinv_E1 : ∀ x, Sinv x = true → E1 x = false := by
    intro x hix
    dsimp [E1]
    by_cases hxe : x = Gops.one
    · subst hxe
      dsimp [Sinv] at hix
      rw [inv_one] at hix
      exact False.elim (h1S hix)
    · exact decide_eq_false hxe
  have hSinv_I2 : ∀ x, Sinv x = true → I2 x = false := by
    intro x hix
    dsimp [I2]
    by_cases hx2 : Gops.mul x x = Gops.one
    · have hinv : Gops.inv x = x := inv_eq_of_mul_eq_one Gops hx2
      dsimp [Sinv] at hix
      rw [hinv] at hix
      have hno := hInvPF.2 x hix
      rw [hinv] at hno
      exact False.elim (hno hix)
    · rw [decide_eq_false hx2, Bool.and_false]
  have hE1_I2 : ∀ x, E1 x = true → I2 x = false := by
    intro x hx
    dsimp [E1] at hx
    have hxe : x = Gops.one := of_decide_eq_true hx
    subst hxe
    dsimp [I2]
    have hne : ¬ (Gops.one ≠ Gops.one) := fun h => h rfl
    rw [decide_eq_false hne, Bool.false_and]
  have h4 := cardFin_four_disjoint_le S Sinv E1 I2 hS_Sinv hS_E1 hS_I2 hSinv_E1 hSinv_I2 hE1_I2
  rw [hCardSinv, hCardE1, ← Nat.two_mul] at h4
  exact h4
