-- Prove2me | solution 1 for PNPMission.psi_opt
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:33.328592+00:00
-- url     : https://prove2.me/submissions/8dba737b-a81c-4359-b489-d076d2bb1f86

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_3a.hex_a8.Thm_PNPMission_psi_upper
import Theorems.hex_1c.hex_a3.Thm_PNPMission_psi_extend
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : SatOpt Φ o) :
    PsiOpt Φ sg (2 * m + o) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := ho.1
    obtain ⟨τ, -, hτ⟩ := PNPMission.psi_extend Φ sg σ
    exact ⟨τ, by rw [hτ, hσ]⟩
  · rintro _ ⟨τ, rfl⟩
    have h1 := PNPMission.psi_upper Φ sg τ
    have h2 : satVal Φ (restrict τ) ≤ o := ho.2 ⟨restrict τ, rfl⟩
    omega
