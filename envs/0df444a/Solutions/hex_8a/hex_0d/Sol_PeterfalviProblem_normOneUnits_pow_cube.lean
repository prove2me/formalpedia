-- Prove2me | solution 1 for PeterfalviProblem.normOneUnits_pow_cube
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:46.5303+00:00
-- url     : https://prove2.me/submissions/ddda157d-dd0c-4b7b-9bfb-5c1b23ab537c

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_56.hex_ca.Thm_PeterfalviProblem_pow_three_exp_eq_self
import Theorems.hex_89.hex_f6.Thm_PeterfalviProblem_unitElt_mem_U

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (u : normOneUnits p q) : u ^ (e * e * e) = u := by
  refine SemidirectProduct.inr_injective (data.sigma_injective ?_)
  rw [map_pow, map_pow]
  exact pow_three_exp_eq_self data hp hexp (unitElt_mem_U data u)
end PeterfalviProblem
