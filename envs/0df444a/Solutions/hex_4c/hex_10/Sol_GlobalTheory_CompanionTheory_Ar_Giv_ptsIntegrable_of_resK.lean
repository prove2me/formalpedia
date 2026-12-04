-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.ptsIntegrable_of_resK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:06:33.393966+00:00
-- url     : https://prove2.me/submissions/063ca97a-8986-44fa-9e35-7547bd8d6378

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d7.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PtsIntegrable
import Definitions.hex_0c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ResolutionExistsOfResolutionStatementStatement
import Definitions.hex_f8.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegrableOfResolutionStatement
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_T_resolution_exists_of_resolution_statement
import Theorems.hex_df.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_PtsIntegrable_of_resExists_0c0b15db79e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → PtsIntegrableStatement :=
  fun h => GroundTheory.Heights₂.Heights.ForSecondHalf.PtsIntegrable.of_resExists (GlobalTheory.T.resolution_exists_of_resolution_statement h)
end GlobalTheory.CompanionTheory.Ar.Giv
