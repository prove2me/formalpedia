-- Prove2me | solution 1 for GlobalTheory.T.proper_pushforward_coherent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:12.003221+00:00
-- url     : https://prove2.me/submissions/40f48f56-c7e5-4869-ace9-3ca5123edd76

import Mathlib
import Definitions.hex_c1.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherent
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_3f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherentStatement
import Theorems.hex_31.hex_59.Thm_GlobalTheory_CompanionTheory_GE_PushCoh_isCoherent_pushforward_of_isProper
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ {X Z : Scheme.{0}} [IsLocallyNoetherian X] (φ : Z ⟶ X), IsProper φ → ∀ {G : Z.Modules}, IsCoherent G → IsCoherent ((Scheme.Modules.pushforward φ).obj G) := by
  first | exact @GlobalTheory.CompanionTheory.GE.PushCoh.isCoherent_pushforward_of_isProper | exact GlobalTheory.CompanionTheory.GE.PushCoh.isCoherent_pushforward_of_isProper | (intros; apply GlobalTheory.CompanionTheory.GE.PushCoh.isCoherent_pushforward_of_isProper <;> assumption)
