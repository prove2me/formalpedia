-- Prove2me | solution 1 for PeterfalviProblem.legWeight_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:36:01.277486+00:00
-- url     : https://prove2.me/submissions/110f40a2-3b6b-4b59-ada9-15e0374a8b4e

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (Kp Kr : GaloisField p q) : legWeight Kp Kr false = -Kr := rfl
end PeterfalviProblem
