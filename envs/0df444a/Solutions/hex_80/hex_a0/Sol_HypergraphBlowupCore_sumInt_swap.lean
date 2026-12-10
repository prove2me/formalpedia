-- Prove2me | solution 1 for HypergraphBlowupCore.sumInt_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:14:41.672188+00:00
-- url     : https://prove2.me/submissions/802a70fb-3dac-4dcd-b579-4fbca5195095

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM
import Theorems.hex_bf.hex_12.Thm_HypergraphBlowupCore_sumInt_add
import Theorems.hex_1f.hex_34.Thm_HypergraphBlowupCore_sumInt_const

open HypergraphBlowupCore

theorem solution (m n : Nat) (f : Fin m → Fin n → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    have h0 := sumInt_const n 0
    omega
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumInt_add]
