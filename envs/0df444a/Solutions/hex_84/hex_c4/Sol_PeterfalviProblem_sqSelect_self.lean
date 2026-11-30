-- Prove2me | solution 1 for PeterfalviProblem.sqSelect_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:32.871842+00:00
-- url     : https://prove2.me/submissions/efd3c252-d5a2-43ff-88a3-5e7e0f27b799

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution {x lam : GaloisField p q} : sqSelect x lam lam = lam := ite_self lam
end PeterfalviProblem
