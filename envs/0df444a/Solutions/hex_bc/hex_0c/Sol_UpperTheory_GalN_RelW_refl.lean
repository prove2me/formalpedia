-- Prove2me | solution 1 for UpperTheory.GalN.RelW.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:49.483966+00:00
-- url     : https://prove2.me/submissions/abae2a7b-f32b-4d04-beef-c5d7fcb2cb10

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace RelW
theorem _root_.solution {w : PlE H} (x : A.LP w) : RelW N A x x := ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ k => k⟩
end RelW
end UpperTheory.GalN
