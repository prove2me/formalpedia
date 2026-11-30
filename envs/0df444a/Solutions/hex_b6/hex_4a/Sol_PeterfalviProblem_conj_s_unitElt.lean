-- Prove2me | solution 1 for PeterfalviProblem.conj_s_unitElt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:00.369953+00:00
-- url     : https://prove2.me/submissions/e10619e4-a4cd-4d87-98d1-bccf7f0787f4

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_20.hex_ae.Thm_PeterfalviProblem_inr_inv_mul_primeLineGenerator_mul_inr


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (u : normOneUnits p q) :
    (unitElt data u)⁻¹ * data.s * unitElt data u =
      fieldHom data (Multiplicative.ofAdd
        (((u⁻¹ : normOneUnits p q) : (GaloisField p q)ˣ) : GaloisField p q)) := by
  have hval := inr_inv_mul_primeLineGenerator_mul_inr p q u
  rw [unitElt, Witness.s, ← map_inv data.sigma, ← map_mul data.sigma,
    ← map_mul data.sigma, hval]
  rfl
end PeterfalviProblem
