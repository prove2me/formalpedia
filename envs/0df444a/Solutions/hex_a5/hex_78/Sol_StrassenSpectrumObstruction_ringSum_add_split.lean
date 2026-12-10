-- Prove2me | solution 1 for StrassenSpectrumObstruction.ringSum_add_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:44:14.209276+00:00
-- url     : https://prove2.me/submissions/8a63c948-b630-4e1a-8eb5-72286ba27086

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_c4.hex_28.Thm_StrassenSpectrumObstruction_ringSum_ext

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) (a : Nat) :
    ∀ (b : Nat) (f : Fin (a + b) → K),
      ringSum R (a + b) f =
        R.add (ringSum R a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩))
              (ringSum R b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
  | 0, f => by
      simp only [ringSum]
      rw [R.add_comm _ R.zero, R.zero_add]
      exact ringSum_ext R a _ _ (fun _ => rfl)
  | k + 1, f => by
      change R.add (ringSum R (a + k) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                   (f ⟨a + k, Nat.lt_succ_self (a + k)⟩) = _
      rw [solution R a k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      rw [R.add_assoc]
      rfl
