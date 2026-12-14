-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_continuous_evalQ_d8daaaab627c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:07.928012+00:00
-- url     : https://prove2.me/submissions/e0fa9495-2273-4589-a722-9e7753ded7db

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSymMeasure
variable {κ : Type} [Fintype κ]
omit [Fintype κ]
theorem solution (b : MvPolynomial (Ix κ) ℚ) :
    Continuous fun z : Ix κ → ℂ => eval z (map (algebraMap ℚ ℂ) b) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold eval; try unfold map; try unfold algebraMap; first | fun_prop | continuity | measurability | simp_all | aesop)
