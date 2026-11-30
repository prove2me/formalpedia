-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_not_horizontal_of_charOf_e3772c245c0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:26:27.393681+00:00
-- url     : https://prove2.me/submissions/0235c752-0b24-4540-8507-79686131cd00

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
theorem _root_.solution {W : Ideal (MRing ι)} (hc : charOf W ≠ 0) : ¬ IsHorizontal W := by
  intro h
  apply hc
  rw [charOf, (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mp h, Int.natAbs_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel
