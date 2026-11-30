-- Prove2me | solution 2 for Scott1980.Neighborhood.exercise_8_16
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:42.419607+00:00
-- url     : https://prove2.me/submissions/8778e46e-8432-4642-a988-63e8aa4f394e

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_74.hex_44.Def_Scott1980_Neighborhood_Theorem88m
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Theorems.hex_0a.hex_44.Thm_Scott1980_Neighborhood_isFinitaryProjection_le_iff_fixedNbhd_subsystem
import Theorems.hex_92.hex_eb.Thm_Scott1980_Neighborhood_fixedNbhd_isEffectivelyGiven


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution :
    (∀ {a b : ApproximableMap E E}, IsFinitaryProjection a → IsFinitaryProjection b →
        (a ≤ b ↔ fixedNbhd a ◁ fixedNbhd b)) ∧
      (∀ {P : ComputablePresentation E} {a : ApproximableMap E E},
        IsComputableMap P P a → (fixedNbhd a).IsEffectivelyGiven) :=
  ⟨fun ha hb => isFinitaryProjection_le_iff_fixedNbhd_subsystem ha hb,
    fun hcomp => fixedNbhd_isEffectivelyGiven hcomp⟩
end Scott1980.Neighborhood
