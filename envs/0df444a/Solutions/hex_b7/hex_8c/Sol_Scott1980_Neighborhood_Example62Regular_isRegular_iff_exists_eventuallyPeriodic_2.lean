-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62Regular.isRegular_iff_exists_eventuallyPeriodic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:40.063169+00:00
-- url     : https://prove2.me/submissions/dc370d1e-cc0a-4b31-821b-45065cdb5c35

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
import Theorems.hex_0d.hex_2c.Thm_Scott1980_Neighborhood_Example62Regular_select_apply
import Theorems.hex_44.hex_29.Thm_Scott1980_Neighborhood_Example62Regular_select_nil
import Theorems.hex_a7.hex_f6.Thm_Scott1980_Neighborhood_Example62Regular_pos_select
import Theorems.hex_55.hex_82.Thm_Scott1980_Neighborhood_Example62Regular_mem_treeLang
import Theorems.hex_34.hex_80.Thm_Scott1980_Neighborhood_Example62Regular_eventuallyPeriodic_iff_isRegular
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_apply
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_nil
attribute [local simp] Scott1980.Neighborhood.Example62Regular.pos_select
attribute [local simp] Scott1980.Neighborhood.Example62Regular.mem_treeLang

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution (L : Language (Fin n)) :
    L.IsRegular ↔ ∃ a : Tree n, EventuallyPeriodic a ∧ treeLang a = L := by
  classical
  constructor
  · intro hL
    refine ⟨fun σ => decide (σ ∈ L), ?_, ?_⟩
    · have hlang : treeLang (fun σ => decide (σ ∈ L)) = L := by
        ext σ; simp only [mem_treeLang, decide_eq_true_eq]
      rw [eventuallyPeriodic_iff_isRegular, hlang]; exact hL
    · ext σ; simp only [mem_treeLang, decide_eq_true_eq]
  · rintro ⟨a, hEP, rfl⟩
    exact (eventuallyPeriodic_iff_isRegular a).mp hEP
end Scott1980.Neighborhood.Example62Regular
