-- Prove2me | solution 2 for GlobalTheory.InertTrivial.proj_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:58:29.100623+00:00
-- url     : https://prove2.me/submissions/17fcfa49-ec12-422e-b383-f8f909ea4e34

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjInvolutiveAndExistsHalfIdempotent
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_db.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNormStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_a4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimeNatCastMem
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTrivialAtInertPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.InertTrivial
variable {A : Type} [CommRing A]
theorem solution (e : A) (he : e * e = e) (x : Aˣ) :
    (((proj e he x)⁻¹ : Aˣ) : A) = e * ((x⁻¹ : Aˣ) : A) + (1 - e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
