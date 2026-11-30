-- Prove2me | solution 1 for PeterfalviProblem.normOneVal_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:31:16.380634+00:00
-- url     : https://prove2.me/submissions/a5039c02-5ade-41e8-a9ed-bd6b11fc95f6

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (u v : normOneUnits p q) :
    normOneVal (u * v) = normOneVal u * normOneVal v := rfl
end PeterfalviProblem
