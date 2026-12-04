-- Prove2me | solution 1 for PNPMission.nae_sat_completeness
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:20.640429+00:00
-- url     : https://prove2.me/submissions/0af84c06-8c91-453e-a6da-f91857eb1f8b

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_f6.hex_b8.Thm_PNPMission_nae_sat_opt
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (c : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : c * (m : ℚ) ≤ (o : ℚ)) :
    (7 + c) / 8 * ((8 * m : ℕ) : ℚ) ≤ (O : ℚ) := by
  have hOeq : O = 7 * m + o := IsGreatest.unique hO (PNPMission.nae_sat_opt Φ sg ho)
  have hOq : (O : ℚ) = 7 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith
