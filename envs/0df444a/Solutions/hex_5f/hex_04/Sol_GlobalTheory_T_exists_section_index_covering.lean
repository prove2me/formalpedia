-- Prove2me | solution 1 for GlobalTheory.T.exists_section_index_covering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:48:10.547484+00:00
-- url     : https://prove2.me/submissions/196f999c-1e46-486b-ac7a-020b770284af

import Mathlib
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionIndexCovering
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_0e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionIndexCoveringStatement
import Theorems.hex_fe.hex_68.Thm_GlobalTheory_OriginChart_exists_chart_lbPow_eSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K'' : Type) [Field K''] (P : Out.PolAV (Sp K'')) (N : ℕ), ∃ i₀ : (lbPow P.L N).ι, ⊤ ≤ (eSec P.A) ⁻¹ᵁ (lbPow P.L N).U i₀ := by
  first | exact @GlobalTheory.OriginChart.exists_chart_lbPow_eSec | exact GlobalTheory.OriginChart.exists_chart_lbPow_eSec | (intros; apply GlobalTheory.OriginChart.exists_chart_lbPow_eSec <;> assumption)
end _root_.GlobalTheory.T
