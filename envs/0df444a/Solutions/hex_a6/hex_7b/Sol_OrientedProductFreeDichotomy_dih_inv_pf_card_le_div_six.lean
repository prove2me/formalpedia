-- Prove2me | solution 1 for OrientedProductFreeDichotomy.dih_inv_pf_card_le_div_six
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:07:56.215408+00:00
-- url     : https://prove2.me/submissions/1cca84ea-a927-4b01-9e75-1ddcbb66264e

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_30.hex_aa.Thm_OrientedProductFreeDichotomy_cardFin_zero_of_false
import Theorems.hex_cb.hex_db.Thm_OrientedProductFreeDichotomy_dih_inv_pf_contained_in_base
import Theorems.hex_78.hex_64.Thm_OrientedProductFreeDichotomy_mu_inv_le_div_three

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (Hops : AbGroupOps (Fin n))
    (S : Fin n × Bool → Bool)
    (hInvPF : IsInvPF (dihOps Hops) (fun x => S x = true)) :
    let U : Fin n → Bool := fun a => S (a, false)
    let V : Fin n → Bool := fun a => S (a, true)
    cardFin V = 0 ∧ 3 * (cardFin U + cardFin V) ≤ n := by
  intro U V
  have hVfalse : ∀ a : Fin n, V a = false := by
    intro a
    cases hva : V a
    · rfl
    · exact False.elim (dih_inv_pf_contained_in_base Hops (fun x => S x = true) hInvPF a hva)
  have hV0 : cardFin V = 0 := cardFin_zero_of_false V hVfalse
  have hU_invPF : IsInvPF Hops.toGroupOps (fun a => U a = true) := by
    refine ⟨?_, ?_⟩
    · intro a b ha hb hab
      exact hInvPF.1 (a, false) (b, false) ha hb hab
    · intro a ha hia
      exact hInvPF.2 (a, false) ha hia
  have hUle := mu_inv_le_div_three Hops.toGroupOps U hU_invPF
  rw [hV0, Nat.add_zero]
  exact ⟨rfl, hUle⟩
