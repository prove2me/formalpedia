-- Prove2me | solution 1 for GlobalTheory.PassPolyPow.aeval_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:25:25.566554+00:00
-- url     : https://prove2.me/submissions/9f27c86c-bad7-41db-9894-b1545ba22b7a

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_05.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPoly
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPolyPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
open GlobalTheory GlobalTheory.PassPolyPow
namespace GlobalTheory.PassPolyPow
theorem _root_.solution {L M : Type} [Field L] [AddCommGroup M] [Module L M] (f : Module.End L M)
    (p q : L[X]) (x : M) : Polynomial.aeval f (p * q) x = Polynomial.aeval f p (Polynomial.aeval f q x) := by
  rw [map_mul, Module.End.mul_apply]
end GlobalTheory.PassPolyPow
