-- Prove2me | solution 2 for SetColoringErdosGyarfasSharp.unionCardFin_append_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:40:28.467853+00:00
-- url     : https://prove2.me/submissions/f60e01d2-c423-428a-84df-dab6f561f7dc

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_18.hex_c0.Thm_SetColoringErdosGyarfasSharp_sumNat_le

open SetColoringErdosGyarfasSharp

theorem solution {n : Nat} (A B : List (Fin n → Bool)) :
    unionCardFin (A ++ B) ≤ unionCardFin A + unionCardFin B := by
  unfold unionCardFin countFin unionMemFin sumFin
  rw [← sumNat_add]
  apply sumNat_le; intro i hi; simp only [dite_pos hi, List.any_append]
  cases A.any (fun e => e ⟨i, hi⟩) <;> cases B.any (fun e => e ⟨i, hi⟩) <;> decide
