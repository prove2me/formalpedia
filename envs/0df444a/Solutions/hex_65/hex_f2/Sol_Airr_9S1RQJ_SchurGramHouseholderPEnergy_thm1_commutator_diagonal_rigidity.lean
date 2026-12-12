-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:00:36.140462+00:00
-- url     : https://prove2.me/submissions/b48c4fe4-5c57-478e-99ef-c12e173fce56

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ
import Theorems.hex_6a.hex_3e.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_scale_left
import Theorems.hex_1d.hex_e9.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_zero_left
import Theorems.hex_08.hex_36.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm1_commutator_zero_leakage_coord

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r) :
    (normSqFin a - normSqFin c) * normSqFin b = 0 := by
  have h1 : (normSqFin a - normSqFin c) * normSqFin b =
      dotFin (fun s => (normSqFin a - normSqFin c) * b s) b := by
    unfold normSqFin; rw [dotFin_scale_left]
  rw [h1]
  have hz : (fun s => (normSqFin a - normSqFin c) * b s) = (fun _ => 0) := by
    funext s
    exact thm1_commutator_zero_leakage_coord a b c horth hcomm s
  rw [hz, dotFin_zero_left]
