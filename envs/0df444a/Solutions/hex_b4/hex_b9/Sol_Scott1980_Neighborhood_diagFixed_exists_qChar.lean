-- Prove2me | solution 1 for Scott1980.Neighborhood.diagFixed_exists_qChar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:20.535838+00:00
-- url     : https://prove2.me/submissions/18c48828-4b99-4409-908a-7469be49a091

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Theorems.hex_38.hex_dd.Thm_Scott1980_Neighborhood_diagFixed_isREPred
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution {P : ComputablePresentation V} {a : ApproximableMap V V}
    (ha : IsComputableMap P P a) :
    ∃ qChar : ℕ → ℕ, Nat.Primrec qChar ∧
      ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1 := by
  obtain ⟨q, hq, hqe⟩ := diagFixed_isREPred ha
  obtain ⟨f, hf, hfe⟩ := hq
  exact ⟨f, hf, fun n => (hqe n).trans (exists_congr (fun i => hfe _))⟩
end Scott1980.Neighborhood
