-- Prove2me | solution 1 for PNPMission.xor_sat_iff_xsat_sat
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:53.629531+00:00
-- url     : https://prove2.me/submissions/db19ccb4-92c6-4eb9-a56a-078d9301c537

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_98.hex_b7.Thm_PNPMission_xsat_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem xorVal_le' {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xorVal Ψ σ ≤ m := by
  have h : xorVal Ψ σ ≤ ∑ _i : Fin m, 1 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold xorOrClause
    cases (litVal σ (Ψ i).1 || (litVal σ (Ψ i).2.1 ^^ litVal σ (Ψ i).2.2)) <;> simp
  simpa using h

theorem solution {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) :
    (∃ σ : V → Bool, xorVal Ψ σ = m) ↔ ∃ σ : V → Bool, xsatVal Ψ σ = 2 * m := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, by rw [PNPMission.xsat_value, hσ]; ring⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [PNPMission.xsat_value] at hσ
    have := xorVal_le' Ψ σ
    omega
