-- Prove2me | solution 1 for PNPMission.sat_iff_psi_sat
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:35.633152+00:00
-- url     : https://prove2.me/submissions/82e8434d-2e67-491a-8122-2f38595eb237

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_3a.hex_a8.Thm_PNPMission_psi_upper
import Theorems.hex_1c.hex_a3.Thm_PNPMission_psi_extend
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem satVal_le' {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (σ : V → Bool) :
    satVal Φ σ ≤ m := by
  have h : satVal Φ σ ≤ ∑ _i : Fin m, 1 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold orClause
    cases (litVal σ (Φ i).1 || litVal σ (Φ i).2.1 || litVal σ (Φ i).2.2) <;> simp
  simpa using h

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) :
    (∃ σ : V → Bool, satVal Φ σ = m) ↔ ∃ τ : Target V m → Bool, psiVal Φ sg τ = 3 * m := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, -, hτ⟩ := PNPMission.psi_extend Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]; ring⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨restrict τ, ?_⟩
    have h1 := PNPMission.psi_upper Φ sg τ
    have h2 := satVal_le' Φ (restrict τ)
    omega
