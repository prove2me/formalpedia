-- Prove2me | solution 1 for StabilizerChromaticChasm.nodup_length_le_of_subset
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:47:41.703174+00:00
-- url     : https://prove2.me/submissions/76773548-2eb1-4c4e-b996-f713e032af6c

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution {γ : Type} [DecidableEq γ] :
    ∀ (L U : List γ), L.Nodup → (∀ x ∈ L, x ∈ U) → L.length ≤ U.length := by
  intro L
  induction L with
  | nil =>
    intro U _ _
    exact Nat.zero_le _
  | cons a t ih =>
    intro U hnd hsub
    have hnd_cons := List.nodup_cons.mp hnd
    have haU : a ∈ U := hsub a (List.mem_cons_self ..)
    have hsub_t : ∀ x ∈ t, x ∈ U.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd_cons.1 (h ▸ hx)
      have hxU : x ∈ U := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hxa).mpr hxU
    have hlt := ih (U.erase a) hnd_cons.2 hsub_t
    have herase : (U.erase a).length + 1 = U.length := by
      rw [List.length_erase_of_mem haU]
      have hpos : 0 < U.length := List.length_pos_of_mem haU
      omega
    simp only [List.length_cons]
    omega
