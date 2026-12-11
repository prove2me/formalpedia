-- Prove2me | solution 1 for OrientedProductFreeDichotomy.mu_inv_le_div_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:07:22.367925+00:00
-- url     : https://prove2.me/submissions/4bf558cb-6081-4613-9a48-862303df554d

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_9e.hex_33.Thm_OrientedProductFreeDichotomy_cardFin_bijection
import Theorems.hex_08.hex_f7.Thm_OrientedProductFreeDichotomy_cardFin_pos_exists
import Theorems.hex_6d.hex_4d.Thm_OrientedProductFreeDichotomy_cardFin_three_disjoint_le
import Theorems.hex_80.hex_27.Thm_OrientedProductFreeDichotomy_inv_pf_three_sets_disjoint

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (Gops : GroupOps (Fin n)) (S : Fin n → Bool)
    (hInvPF : IsInvPF Gops (fun x => S x = true)) :
    3 * cardFin S ≤ n := by
  cases hsz : cardFin S with
  | zero => exact Nat.zero_le n
  | succ k =>
    have hpos : 0 < cardFin S := hsz ▸ Nat.succ_pos k
    rcases cardFin_pos_exists S hpos with ⟨s, hs⟩
    let Sinv : Fin n → Bool := fun x => S (Gops.inv x)
    let Ls : Fin n → Bool := fun x => S (Gops.mul s x)
    have hCardSinv : cardFin Sinv = cardFin S :=
      cardFin_bijection S Gops.inv Gops.inv (inv_inv Gops) (inv_inv Gops)
    have hCardLs : cardFin Ls = cardFin S :=
      cardFin_bijection S (Gops.mul s) (Gops.mul (Gops.inv s))
        (fun x => by rw [← Gops.mul_assoc, Gops.inv_mul, Gops.one_mul])
        (fun y => by rw [← Gops.mul_assoc, Gops.mul_inv, Gops.one_mul])
    have hDisj3 := inv_pf_three_sets_disjoint Gops (fun x => S x = true) hInvPF s hs
    have hS_Sinv : ∀ x : Fin n, S x = true → Sinv x = false := by
      intro x hx
      cases hix : Sinv x
      · rfl
      · exact False.elim (hDisj3.1 x hx hix)
    have hS_Ls : ∀ x : Fin n, S x = true → Ls x = false := by
      intro x hx
      cases hlx : Ls x
      · rfl
      · have heq : x = Gops.mul (Gops.inv s) (Gops.mul s x) := by
          rw [← Gops.mul_assoc, Gops.inv_mul, Gops.one_mul]
        exact False.elim (hDisj3.2.1 x (Gops.mul s x) hx hlx heq)
    have hSinv_Ls : ∀ x : Fin n, Sinv x = true → Ls x = false := by
      intro x hix
      cases hlx : Ls x
      · rfl
      · have heq : Gops.inv (Gops.inv x) = Gops.mul (Gops.inv s) (Gops.mul s x) := by
          rw [inv_inv, ← Gops.mul_assoc, Gops.inv_mul, Gops.one_mul]
        exact False.elim (hDisj3.2.2 (Gops.inv x) (Gops.mul s x) hix hlx heq)
    have hLe := cardFin_three_disjoint_le S Sinv Ls hS_Sinv hS_Ls hSinv_Ls
    rw [hCardSinv, hCardLs] at hLe
    have h3 : 3 * cardFin S = cardFin S + cardFin S + cardFin S := by
      rw [Nat.succ_mul, Nat.two_mul]
    rw [← hsz, h3]
    exact hLe
