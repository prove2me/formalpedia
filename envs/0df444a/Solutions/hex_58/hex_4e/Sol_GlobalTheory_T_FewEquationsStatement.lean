-- Prove2me | solution 1 for GlobalTheory.T.FewEquationsStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:01:53.228104+00:00
-- url     : https://prove2.me/submissions/cf0393da-2963-4207-82d7-9c7fa4cc8614

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_ee.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FewEquationsStatement
import Definitions.hex_97.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FewEquationsStatementStatement
import Theorems.hex_a1.hex_56.Thm_GlobalTheory_CompanionTheory_FewEq_fewEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FewEqSt := by
  first | exact @GlobalTheory.CompanionTheory.FewEq.fewEq | exact GlobalTheory.CompanionTheory.FewEq.fewEq | (intros; apply GlobalTheory.CompanionTheory.FewEq.fewEq <;> assumption)
end _root_.GlobalTheory.T
