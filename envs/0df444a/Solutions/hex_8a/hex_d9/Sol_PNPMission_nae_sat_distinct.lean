-- Prove2me | solution 1 for PNPMission.nae_sat_distinct
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:54:09.191771+00:00
-- url     : https://prove2.me/submissions/6fdb1b40-463d-44e5-9c23-7807066f0ad8

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_1c.hex_cd.Thm_PNPMission_xsat_distinct
import Theorems.hex_3d.hex_88.Thm_PNPMission_xi_distinct
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ naeSatBlock Φ sg i, Distinct cl := by
  intro i cl hcl
  unfold naeSatBlock at hcl
  rw [List.mem_flatMap] at hcl
  obtain ⟨c, hc, hcl⟩ := hcl
  have hcd := PNPMission.xi_distinct Φ sg hΦ i c hc
  exact PNPMission.xsat_distinct (fun _ : Fin 1 => c) (fun _ => hcd) 0 cl hcl
