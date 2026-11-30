-- Prove2me | solution 1 for PeterfalviProblem.fieldHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:34:10.824153+00:00
-- url     : https://prove2.me/submissions/3e95f488-be14-4470-8538-a09577ee1a75

import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) :
    Function.Injective (fieldHom data) :=
  data.sigma_injective.comp SemidirectProduct.inl_injective
end PeterfalviProblem
