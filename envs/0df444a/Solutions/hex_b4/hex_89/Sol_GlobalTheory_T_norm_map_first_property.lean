-- Prove2me | solution 1 for GlobalTheory.T.norm_map_first_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:14.167485+00:00
-- url     : https://prove2.me/submissions/0af35a71-8ea7-42c5-85cf-2f49d23671e1

import Mathlib
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_cd.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstPropertyStatement
import Theorems.hex_15.hex_55.Thm_GlobalTheory_CompanionTheory_NormOnto_norm_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.N1 := by
  first | exact @GlobalTheory.CompanionTheory.NormOnto.norm_onto | exact GlobalTheory.CompanionTheory.NormOnto.norm_onto | (intros; apply GlobalTheory.CompanionTheory.NormOnto.norm_onto <;> assumption)
end _root_.GlobalTheory.T
