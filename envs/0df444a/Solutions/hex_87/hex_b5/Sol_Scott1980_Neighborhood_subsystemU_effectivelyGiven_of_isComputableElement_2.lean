-- Prove2me | solution 2 for Scott1980.Neighborhood.subsystemU_effectivelyGiven_of_isComputableElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:36.21214+00:00
-- url     : https://prove2.me/submissions/42145f1c-511e-4cba-b3f6-1e388fc897d1

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
import Theorems.hex_ed.hex_48.Thm_Scott1980_Neighborhood_subsystemU_element_computable_iff

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}
variable (r : ℕ → ℕ) (x : (SubD UComputablePresentation).Element)
namespace Scott1980.Neighborhood
theorem _root_.solution
    (hx : IsComputableElement (SubDPresentation UComputablePresentation) x) :
    (toSubsystemSys UComputablePresentation x).IsEffectivelyGiven := by
  obtain ⟨r, hr, hspec⟩ := (subsystemU_element_computable_iff UComputablePresentation x).mp hx
  exact ⟨Q'xPresentation r x hr hspec⟩
end Scott1980.Neighborhood
