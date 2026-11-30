-- Prove2me | solution 1 for Scott1980.Neighborhood.DprimeUCode_projectionPair_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:25.8332+00:00
-- url     : https://prove2.me/submissions/f191803f-8aa6-44aa-bab6-c9c4c226cb6a

import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Theorems.hex_b6.hex_4d.Thm_Scott1980_Neighborhood_DprimeUCode_inj_isComputableMap
import Theorems.hex_2c.hex_80.Thm_Scott1980_Neighborhood_DprimeUCode_proj_isComputableMap
import Theorems.hex_81.hex_58.Thm_Domain_Recursive_REPred_proj


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution :
    IsComputableMap (DprimeUCodePresentation P) UComputablePresentation
        (DprimeUCode_subsystem P).inj ∧
      IsComputableMap UComputablePresentation (DprimeUCodePresentation P)
        (DprimeUCode_subsystem P).proj :=
  ⟨DprimeUCode_inj_isComputableMap P, DprimeUCode_proj_isComputableMap P⟩
end Scott1980.Neighborhood
