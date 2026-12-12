-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:57:58.894662+00:00
-- url     : https://prove2.me/submissions/75bdee31-d574-4c04-8680-95a9d8970612

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF
import Theorems.hex_33.hex_fc.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_add_left
import Theorems.hex_fe.hex_a4.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_comm
import Theorems.hex_88.hex_b0.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_scale_left
import Theorems.hex_39.hex_0c.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_sub_left

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution {d : Nat} (a b c : Fin d → Int) (s : Fin d) :
    (normSqFin a - normSqFin c) * b s - dotFin (fun r => a r + c r) b * (a s - c s) =
    dotFin (fun r => a r + c r) (fun r => (a r - c r) * b s - b r * (a s - c s)) := by
  have hdiff : normSqFin a - normSqFin c = dotFin (fun r => a r + c r) (fun r => a r - c r) := by
    unfold normSqFin
    rw [dotFin_add_left, dotFin_comm a (fun r => a r - c r), dotFin_comm c (fun r => a r - c r)]
    rw [dotFin_sub_left, dotFin_sub_left, dotFin_comm c a]
    omega
  rw [hdiff]
  rw [dotFin_comm (fun r => a r + c r) (fun r => (a r - c r) * b s - b r * (a s - c s))]
  rw [dotFin_sub_left]
  have h1 : dotFin (fun r => (a r - c r) * b s) (fun r => a r + c r) =
      dotFin (fun r => a r + c r) (fun r => a r - c r) * b s := by
    have : (fun r => (a r - c r) * b s) = (fun r => b s * (a r - c r)) := by
      funext r; exact Int.mul_comm _ _
    rw [this, dotFin_scale_left, dotFin_comm, Int.mul_comm]
  have h2 : dotFin (fun r => b r * (a s - c s)) (fun r => a r + c r) =
      dotFin (fun r => a r + c r) b * (a s - c s) := by
    have : (fun r => b r * (a s - c s)) = (fun r => (a s - c s) * b r) := by
      funext r; exact Int.mul_comm _ _
    rw [this, dotFin_scale_left, dotFin_comm, Int.mul_comm]
  rw [h1, h2]
