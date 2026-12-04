-- Prove2me | solution 1 for PNPMission.nae_sat_upper
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:13.836053+00:00
-- url     : https://prove2.me/submissions/06943f3d-46a4-4d61-a62a-e3cb80e93d08

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_7e.hex_9b.Thm_PNPMission_nae_sat_value
import Theorems.hex_d3.hex_98.Thm_PNPMission_xiVal_le
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    naeSatVal Φ sg τ ≤ 7 * m + naeVal Φ (restrict τ) := by
  rw [PNPMission.nae_sat_value]
  have := PNPMission.xiVal_le Φ sg τ
  omega
