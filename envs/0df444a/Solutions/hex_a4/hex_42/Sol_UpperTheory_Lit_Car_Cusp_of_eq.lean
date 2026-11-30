-- Prove2me | solution 1 for UpperTheory.Lit.Car.Cusp.of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:25:20.147785+00:00
-- url     : https://prove2.me/submissions/7ca471fe-e1c3-4257-a4bd-2c2e3cfe70fd

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.Lit.Car
namespace Cusp
theorem _root_.solution {w : PlE H} {x y : A.LP w} (e : x = y) : Cusp N A x y :=
  ⟨RelA.of_eq e, fun _ _ h => e ▸ h, fun _ => e⟩
end Cusp
end UpperTheory.Lit.Car
