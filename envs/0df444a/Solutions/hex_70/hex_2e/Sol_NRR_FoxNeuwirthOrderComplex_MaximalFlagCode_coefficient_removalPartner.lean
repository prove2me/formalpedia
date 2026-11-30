-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.coefficient_removalPartner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:50:01.229809+00:00
-- url     : https://prove2.me/submissions/2315dbbb-a088-47ce-8e0e-a474f10292e0

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Theorems.hex_29.hex_3a.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_permSignInt_swap_trans
import Theorems.hex_c9.hex_09.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_eQ_castSucc_ne_succ

set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution
    (hp : Nat.Prime p) (i : Fin (p - 2)) (z : Code p) :
    coefficient (removalPartner hp i z) = - coefficient z := by
  unfold coefficient removalPartner
  rw [permSignInt_swap_trans z.removal _ _ (eQ_castSucc_ne_succ hp i)]
  ring
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
