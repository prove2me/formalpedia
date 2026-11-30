-- Prove2me | solution 1 for Scott1980.Neighborhood.Dsol_isomorphic_funSpace_cCombinator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:22:47.2622+00:00
-- url     : https://prove2.me/submissions/d9135ef7-a3fc-4f19-bb0d-9ddb9d8b9fbc

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Theorems.hex_a4.hex_01.Thm_Scott1980_Neighborhood_isFinitaryProjection_cCombinator
import Theorems.hex_f4.hex_d2.Thm_Scott1980_Neighborhood_ht_tOpMap
import Theorems.hex_32.hex_13.Thm_Scott1980_Neighborhood_hT_TArrow
import Theorems.hex_2c.hex_65.Thm_Scott1980_Neighborhood_Exercise823_fixedDomain_fixOp_iso_T
import Theorems.hex_6a.hex_10.Thm_Scott1980_Neighborhood_Exercise823_isFinitaryProjection_fixOp
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution :
    fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)) ≅ᴰ
      funSpace (fixedNbhd (Exercise823.fixOp (tOpMap cCombinator))) (fixedNbhd cCombinator) := by
  have hht := ht_tOpMap cCombinator isFinitaryProjection_cCombinator
  have hFP := Exercise823.isFinitaryProjection_fixOp (tOpMap cCombinator) hht
  have h1 : Nonempty ((fixedNbhd (Exercise823.fixOp (tOpMap cCombinator))).Element ≃o
      Exercise823.Fix (Exercise823.fixOp (tOpMap cCombinator))) :=
    ⟨fixedNbhd_elementIso_fix hFP⟩
  have h2 := Exercise823.fixedDomain_fixOp_iso_T (tOpMap cCombinator) hht TArrow hT_TArrow
  exact h1.elim fun e1 => h2.elim fun e2 => ⟨e1.trans e2⟩
end Scott1980.Neighborhood
