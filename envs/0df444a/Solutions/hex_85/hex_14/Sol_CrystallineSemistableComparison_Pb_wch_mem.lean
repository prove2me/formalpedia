-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.wch_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:37:25.364956+00:00
-- url     : https://prove2.me/submissions/66fe1438-6f15-49a5-8894-8f573ce8193c

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartOpenMemCoverOfO1Statement
import Definitions.hex_81.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPropertyPropagatesStatement
import Definitions.hex_e5.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartUnionLeSiteStatement
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartRestrictPullBijectiveStatement
import Definitions.hex_e0.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningFiltrationIsFilStatement
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_59.hex_a3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_WchCover
import Theorems.hex_38.hex_d9.Thm_GlobalTheory_T_chart_open_mem_cover_of_O1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (D : E.LineData X) (N : ℕ) (i : X ⟶ PSpace K N),
    IsTautologicalLineAt D N i → ∀ j, wch i j ∈ 𝒱D D := GlobalTheory.T.chart_open_mem_cover_of_O1
end CrystallineSemistableComparison.Pb
