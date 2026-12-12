-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.sumFin_le_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:35:47.378516+00:00
-- url     : https://prove2.me/submissions/82eddf3c-0278-4bc7-abee-8e00d331219d

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
import Theorems.hex_18.hex_c0.Thm_SetColoringErdosGyarfasSharp_sumNat_le

open SetColoringErdosGyarfasSharp

theorem solution {n : Nat} (f : Fin n → Nat) (c : Nat)
    (h : ∀ i : Fin n, f i ≤ c) : sumFin f ≤ n * c := by
  unfold sumFin
  have := sumNat_le n (fun i => if hi : i < n then f ⟨i, hi⟩ else 0) (fun _ => c) (by
    intro i hi
    simp only [dite_pos hi]
    exact h ⟨i, hi⟩)
  rwa [sumNat_const] at this
