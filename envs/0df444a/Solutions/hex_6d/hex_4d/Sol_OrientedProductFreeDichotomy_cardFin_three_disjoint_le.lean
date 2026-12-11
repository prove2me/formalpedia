-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_three_disjoint_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:06:32.475547+00:00
-- url     : https://prove2.me/submissions/79b1fb6c-664b-4701-9828-0bbe564ef6a4

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
import Theorems.hex_b9.hex_bc.Thm_OrientedProductFreeDichotomy_cardFin_disjoint_add
import Theorems.hex_8f.hex_58.Thm_OrientedProductFreeDichotomy_cardFin_le_n

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (A B C : Fin n → Bool)
    (hAB : ∀ x : Fin n, A x = true → B x = false)
    (hAC : ∀ x : Fin n, A x = true → C x = false)
    (hBC : ∀ x : Fin n, B x = true → C x = false) :
    cardFin A + cardFin B + cardFin C ≤ n := by
  have h1 := cardFin_disjoint_add A B hAB
  have hAB_C : ∀ x : Fin n, (A x || B x) = true → C x = false := by
    intro x hx
    cases ha : A x
    · rw [ha, Bool.false_or] at hx
      exact hBC x hx
    · exact hAC x ha
  have h2 := cardFin_disjoint_add (fun x => A x || B x) C hAB_C
  rw [h1] at h2
  rw [← h2]
  exact cardFin_le_n (fun x => (A x || B x) || C x)
