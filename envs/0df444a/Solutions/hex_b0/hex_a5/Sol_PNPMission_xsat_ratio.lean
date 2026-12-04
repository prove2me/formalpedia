-- Prove2me | solution 1 for PNPMission.xsat_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:04.068302+00:00
-- url     : https://prove2.me/submissions/bc7f9d86-38c0-4887-a0ee-fbb1f88e852d

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_98.hex_b7.Thm_PNPMission_xsat_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) {o : ℕ} (ρ : ℚ)
    (σ : V → Bool) (h : ρ * ((m + o : ℕ) : ℚ) ≤ (xsatVal Ψ σ : ℚ)) :
    ρ * ((m + o : ℕ) : ℚ) - (m : ℚ) ≤ (xorVal Ψ σ : ℚ) := by
  have he : (xsatVal Ψ σ : ℚ) = (m : ℚ) + (xorVal Ψ σ : ℚ) := by
    exact_mod_cast PNPMission.xsat_value Ψ σ
  linarith
