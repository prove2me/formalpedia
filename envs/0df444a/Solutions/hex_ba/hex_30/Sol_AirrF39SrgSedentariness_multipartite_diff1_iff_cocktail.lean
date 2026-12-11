-- Prove2me | solution 1 for AirrF39SrgSedentariness.multipartite_diff1_iff_cocktail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:33:23.586796+00:00
-- url     : https://prove2.me/submissions/26764325-447f-42dd-803f-729bce0ff2a3

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (t m : Nat) (ht : t ≥ 2) (hm : m ≥ 2) :
    t * (m - 1) = (t - 1) + 1 ↔ m = 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 2 := ⟨t-2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m-2, by omega⟩
  have e : b + 2 - 1 = b + 1 := by omega
  rw [e]
  have e2 : a + 2 - 1 = a + 1 := by omega
  rw [e2]
  constructor
  · intro h
    have : (a+2)*(b+1) = (a+2)*1 := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  · intro h
    have : b = 0 := by omega
    subst this; omega
