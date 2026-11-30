-- Prove2me | solution 1 for PeterfalviProblem.sqSelect_of_isSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:36:25.287621+00:00
-- url     : https://prove2.me/submissions/7725303d-15f4-45b9-b4cf-6bce1145b656

import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution {x lamP lamM : GaloisField p q} (h : IsSquare x) :
    sqSelect x lamP lamM = lamP := if_pos h
end PeterfalviProblem
