-- Prove2me | solution 1 for PNPMission.xsat_soundness
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:00.919846+00:00
-- url     : https://prove2.me/submissions/55713baf-6b9c-4379-a2e8-89eaad2061dc

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_35.hex_8e.Thm_PNPMission_xsat_opt
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o O : ℕ}
    (ε : ℚ) (ho : XorOpt Ψ o) (hO : XsatOpt Ψ O)
    (h : (o : ℚ) ≤ (3 / 4 + ε) * (m : ℚ)) :
    (O : ℚ) ≤ (7 / 8 + ε / 2) * ((2 * m : ℕ) : ℚ) := by
  have hOeq : O = m + o := IsGreatest.unique hO (PNPMission.xsat_opt Ψ ho)
  have hOq : (O : ℚ) = (m : ℚ) + (o : ℚ) := by exact_mod_cast hOeq
  rw [hOq]
  push_cast
  linarith
