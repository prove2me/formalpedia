-- Prove2me | solution 1 for GlobalTheory.T.hermitian_matrix_green_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:29:17.530264+00:00
-- url     : https://prove2.me/submissions/554aac3c-b05e-4691-a81a-fc9c875732a6

import Mathlib
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue
import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValueStatement
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_63.hex_81.Thm_GlobalTheory_TautDensity_density_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ v : ReciprocityTheory.L2DbarEstimates.V 1, 2 * diagVal (extTrace (fun w : ReciprocityTheory.L2DbarEstimates.V 1 => (Matrix.fromBlocks (Matrix.of fun _ _ => 1 + w 0 * starRingEnd ℂ (w 0)) (Matrix.of fun _ _ => w 0) (Matrix.of fun _ _ => starRingEnd ℂ (w 0)) 1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)) v) (EuclideanSpace.single 0 1) = 1 / Real.pi * (ArithHeightModel.u v ^ 2)⁻¹ := by
  first | exact @GlobalTheory.TautDensity.density_eq | exact GlobalTheory.TautDensity.density_eq | (intros; apply GlobalTheory.TautDensity.density_eq <;> assumption)
end _root_.GlobalTheory.T
