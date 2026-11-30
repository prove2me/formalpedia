-- Prove2me | solution 2 for Scott1980.Neighborhood.piD_rel_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:27:50.829476+00:00
-- url     : https://prove2.me/submissions/40f69875-dc98-4254-971e-ea7fbd9b6442

import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Mathlib.Tactic

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
theorem _root_.solution (d : ApproximableMap U U) {X : Set (ApproximableMap U U)} :
    (piD d).rel X X ↔ ∃ hX : (funSpace U U).mem X, gSection (piDUncurried d) hX ∈ X  := by
  intros
  simp [piDUncurried, piD]
  done

