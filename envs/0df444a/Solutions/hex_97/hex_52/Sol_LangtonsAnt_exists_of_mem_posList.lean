-- Prove2me | solution 1 for LangtonsAnt.exists_of_mem_posList
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:00.138214+00:00
-- url     : https://prove2.me/submissions/ac049311-e30f-4c6b-b116-4d73473b79c9

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies

open LangtonsAnt in
theorem solution :
    ∀ (n : Nat) (σ : State) (z : Cell), z ∈ posList n σ → ∃ j, j < n ∧ (run j σ).pos = z
| 0, _, _, h => by simp [posList] at h
  | n + 1, σ, z, h => by
    rcases List.mem_cons.mp h with e | h'
    · exact ⟨0, by omega, e.symm⟩
    · obtain ⟨j, hj, e⟩ := solution n (step σ) z h'
      exact ⟨j + 1, by omega, e⟩
