-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_shift_le_07a74cd8b687
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:22.41324+00:00
-- url     : https://prove2.me/submissions/3653c0dc-930f-4333-b740-847eb7e646eb

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {a s b : K → ℕ} (h : tdeg b ≤ tdeg a + tdeg s) (m : ℕ) :
    ((tdeg b : ℝ) + 1) ^ m ≤ ((tdeg s : ℝ) + 1) ^ m * ((tdeg a : ℝ) + 1) ^ m := by
  rw [← mul_pow]
  have h' : (tdeg b : ℝ) ≤ tdeg a + tdeg s := by exact_mod_cast h
  have ha : (0 : ℝ) ≤ tdeg a := by positivity
  have hs : (0 : ℝ) ≤ tdeg s := by positivity
  gcongr
  nlinarith
end GroundTheory.Heights₂.Heights.HilbertSamuel
