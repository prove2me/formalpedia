-- Prove2me | solution 1 for PNPMission.nae_sat_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:26.630344+00:00
-- url     : https://prove2.me/submissions/3a1eddd9-ffe3-4d55-8108-06c4aece0f35

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_4e.hex_f2.Thm_PNPMission_nae_sat_upper
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((7 * m + o : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    ρ * ((7 * m + o : ℕ) : ℚ) - 7 * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by
  have hle : (naeSatVal Φ sg τ : ℚ) ≤ 7 * (m : ℚ) + (naeVal Φ (restrict τ) : ℚ) := by
    exact_mod_cast PNPMission.nae_sat_upper Φ sg τ
  linarith
