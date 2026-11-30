-- Prove2me | solution 1 for PositivityTheory.HtPt.Gf.det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:42:03.317422+00:00
-- url     : https://prove2.me/submissions/1ea40593-9051-41e7-bca2-eb65c1fbf2a5

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_7b.hex_f1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsMinorNeZero
import Definitions.hex_af.hex_8d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfCurve
import Definitions.hex_e8.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsVanishingIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gf
variable {o Ω : Type} [CommRing o] [CommRing Ω] [Algebra o Ω] (A : Subalgebra o Ω) {n : Type} [Fintype n]
  [DecidableEq n]
namespace PositivityTheory.HtPt.Gf
theorem _root_.solution {M : Matrix n n Ω} (h : ∀ i j, M i j ∈ A) : M.det ∈ A := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
end PositivityTheory.HtPt.Gf
