-- Prove2me | solution 1 for HypergraphBlowupCore.sumInt_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:13:38.522414+00:00
-- url     : https://prove2.me/submissions/7217bb3f-aa43-4f0e-8b9d-a0518782a521

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem solution (n : Nat) (f g : Fin n → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega
