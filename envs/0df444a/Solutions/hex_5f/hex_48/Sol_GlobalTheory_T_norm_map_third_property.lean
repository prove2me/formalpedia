-- Prove2me | solution 1 for GlobalTheory.T.norm_map_third_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:38:11.999189+00:00
-- url     : https://prove2.me/submissions/d3f4f19b-0940-401a-8b06-8da40a23e77c

import Mathlib
import Definitions.hex_2d.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapThirdProperty
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_75.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapThirdPropertyStatement
import Theorems.hex_47.hex_8a.Thm_GlobalTheory_CompanionTheory_UnitNorm_norm_units_surjective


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
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.N1 → PositivityTheory.Rg.Tf.Loc.N2 → PositivityTheory.Rg.Tf.Loc.N3 := by
  first | exact @GlobalTheory.CompanionTheory.UnitNorm.norm_units_surjective | exact GlobalTheory.CompanionTheory.UnitNorm.norm_units_surjective | (intros; apply GlobalTheory.CompanionTheory.UnitNorm.norm_units_surjective <;> assumption)
end _root_.GlobalTheory.T
