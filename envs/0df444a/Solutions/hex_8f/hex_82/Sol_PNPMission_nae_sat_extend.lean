-- Prove2me | solution 1 for PNPMission.nae_sat_extend
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:16.224168+00:00
-- url     : https://prove2.me/submissions/c32db7dd-829c-49e3-b01f-c5dcaf116ef3

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_7e.hex_9b.Thm_PNPMission_nae_sat_value
import Theorems.hex_e7.hex_4c.Thm_PNPMission_exists_extension
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ naeSatVal Φ sg τ = 7 * m + naeVal Φ σ := by
  obtain ⟨τ, hr, hτ⟩ := PNPMission.exists_extension Φ sg σ
  refine ⟨τ, hr, ?_⟩
  rw [PNPMission.nae_sat_value, hτ]
  ring
