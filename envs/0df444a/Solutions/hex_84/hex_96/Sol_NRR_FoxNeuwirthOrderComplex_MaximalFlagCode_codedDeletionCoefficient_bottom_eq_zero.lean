-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedDeletionCoefficient_bottom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:55.410645+00:00
-- url     : https://prove2.me/submissions/bb4ff515-b89c-4207-b852-cd426b6b35c7

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Theorems.hex_1d.hex_2e.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_codedFaceTerm_bottomPartner
import Theorems.hex_8e.hex_9d.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_bottomPartner_involutive
import Theorems.hex_ad.hex_e3.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_bottomPartner_ne
import Theorems.hex_de.hex_69.Thm_SphereOddDegree_AffineBarycentricSubdivision_finite_sum_cancel_of_fixedPointFree_involution


set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2)) :
    codedDeletionCoefficient hp target bottomDelIdx = 0 := by
  unfold codedDeletionCoefficient
  exact finite_sum_cancel_of_fixedPointFree_involution
    (bottomPartner hp)
    (bottomPartner_involutive hp)
    (bottomPartner_ne hp)
    (codedFaceTerm hp target bottomDelIdx)
    (codedFaceTerm_bottomPartner hp target)
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
