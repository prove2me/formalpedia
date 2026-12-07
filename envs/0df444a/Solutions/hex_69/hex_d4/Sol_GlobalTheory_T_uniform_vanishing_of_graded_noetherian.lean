-- Prove2me | solution 1 for GlobalTheory.T.uniform_vanishing_of_graded_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:03.445515+00:00
-- url     : https://prove2.me/submissions/a56b70b7-5945-4c29-985c-cd186733bd9d

import Mathlib
import Definitions.hex_73.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherian
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_42.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherianStatement
import Theorems.hex_5b.hex_af.Thm_GlobalTheory_CompanionTheory_GE_UV_uniformVanishing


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
theorem _root_.solution : GradedNoeth → UniformVanishing := by
  first | exact @GlobalTheory.CompanionTheory.GE.UV.uniformVanishing | exact GlobalTheory.CompanionTheory.GE.UV.uniformVanishing | (intros; apply GlobalTheory.CompanionTheory.GE.UV.uniformVanishing <;> assumption)
end _root_.GlobalTheory.T
