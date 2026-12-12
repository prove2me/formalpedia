-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.unionCardFin_cons_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:38:28.420846+00:00
-- url     : https://prove2.me/submissions/87285a45-8c23-4955-9e7a-8db39a6c0cb8

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_18.hex_c0.Thm_SetColoringErdosGyarfasSharp_sumNat_le

open SetColoringErdosGyarfasSharp

theorem solution {n : Nat} (e : Fin n → Bool) (S : List (Fin n → Bool)) :
    unionCardFin (e :: S) ≤ countFin n e + unionCardFin S := by
  unfold unionCardFin countFin unionMemFin sumFin
  rw [← sumNat_add]
  apply sumNat_le; intro i hi; simp only [dite_pos hi, List.any_cons]
  rcases Bool.eq_false_or_eq_true (e ⟨i, hi⟩) with he | he <;>
    rcases Bool.eq_false_or_eq_true (S.any (fun f => f ⟨i, hi⟩)) with hS | hS <;>
    simp [he, hS]
