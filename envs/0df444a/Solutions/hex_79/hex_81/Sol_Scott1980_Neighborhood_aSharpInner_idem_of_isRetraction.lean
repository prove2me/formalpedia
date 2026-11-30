-- Prove2me | solution 1 for Scott1980.Neighborhood.aSharpInner_idem_of_isRetraction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:13:50.066136+00:00
-- url     : https://prove2.me/submissions/b1302c0b-71a0-47d3-9c38-c22fb2893e9a

import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Theorems.hex_db.hex_99.Thm_Scott1980_Neighborhood_gMap_selfComp_eq_of_isRetraction
import Theorems.hex_8d.hex_c9.Thm_Scott1980_Neighborhood_aSharpInner_eq
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example61 Proposition77 Exercise717 Exercise510
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
namespace Scott1980.Neighborhood
theorem _root_.solution {a : ApproximableMap U U} (ha : IsRetraction a) :
    IsRetraction (aSharpInner a) := by
  show (aSharpInner a).comp (aSharpInner a) = aSharpInner a
  rw [aSharpInner_eq]
  exact gMap_selfComp_eq_of_isRetraction ha
end Scott1980.Neighborhood
