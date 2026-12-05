-- Prove2me | solution 1 for GlobalTheory.T.coherent_subobject_coherent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:13.236803+00:00
-- url     : https://prove2.me/submissions/cba0323e-665b-4047-adb0-5896f0d70418

import Mathlib
import Definitions.hex_35.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherent
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Theorems.hex_1f.hex_c2.Thm_GlobalTheory_CompanionTheory_GE_isCoherent_subobject


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] {E : X.Modules}, IsCoherent E → ∀ D : Subobject E, (D : X.Modules).IsQuasicoherent → IsCoherent (D : X.Modules) := by
  first | exact @GlobalTheory.CompanionTheory.GE.isCoherent_subobject | exact GlobalTheory.CompanionTheory.GE.isCoherent_subobject | (intros; apply GlobalTheory.CompanionTheory.GE.isCoherent_subobject <;> assumption)
end _root_.GlobalTheory.T
