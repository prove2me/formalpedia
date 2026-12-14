-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_continuous_conjPt__12db1551c9a5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:46.201462+00:00
-- url     : https://prove2.me/submissions/dce26b26-5850-4a39-a7be-88504787f84e

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
theorem solution : Continuous (conjPt : (J → ℂ) → J → ℂ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
