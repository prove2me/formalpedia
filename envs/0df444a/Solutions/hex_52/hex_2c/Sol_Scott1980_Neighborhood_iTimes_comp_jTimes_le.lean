-- Prove2me | solution 1 for Scott1980.Neighborhood.iTimes_comp_jTimes_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:32:16.716496+00:00
-- url     : https://prove2.me/submissions/e0ebe645-284c-48ff-a14d-402f77d5b552

import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_af.hex_25.Thm_Scott1980_Neighborhood_theorem_8_8_b_strong


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
namespace Scott1980.Neighborhood
theorem _root_.solution : iTimes.comp jTimes ≤ idMap U :=
  (theorem_8_8_b_strong prodUUPresentation).choose_spec.choose_spec.2.1
end Scott1980.Neighborhood
