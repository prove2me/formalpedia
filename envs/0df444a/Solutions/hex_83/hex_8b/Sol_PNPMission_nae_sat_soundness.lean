-- Prove2me | solution 1 for PNPMission.nae_sat_soundness
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:23.819291+00:00
-- url     : https://prove2.me/submissions/d5259c7e-3dd2-4b8a-b7a3-a52f8c6cda8a

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_f6.hex_b8.Thm_PNPMission_nae_sat_opt
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o O : ℕ} (s : ℚ) (ho : NaeOpt Φ o) (hO : NaeSatOpt Φ sg O)
    (h : (o : ℚ) ≤ s * (m : ℚ)) :
    (O : ℚ) ≤ (7 + s) / 8 * ((8 * m : ℕ) : ℚ) := by
  have hOeq : O = 7 * m + o := IsGreatest.unique hO (PNPMission.nae_sat_opt Φ sg ho)
  have hOq : (O : ℚ) = 7 * (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith
