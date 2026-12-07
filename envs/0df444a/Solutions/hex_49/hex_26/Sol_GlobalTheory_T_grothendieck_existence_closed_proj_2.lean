-- Prove2me | solution 2 for GlobalTheory.T.grothendieck_existence_closed_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:16.291479+00:00
-- url     : https://prove2.me/submissions/44647bb2-76bf-4941-9159-0d817607ffed

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosedProj
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_73.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosedProjStatement
import Theorems.hex_4f.hex_e8.Thm_GlobalTheory_CompanionTheory_GE_geClosedProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GEClosedProj := by
  first | exact @GlobalTheory.CompanionTheory.GE.geClosedProj | exact GlobalTheory.CompanionTheory.GE.geClosedProj | (intros; apply GlobalTheory.CompanionTheory.GE.geClosedProj <;> assumption)
end _root_.GlobalTheory.T
