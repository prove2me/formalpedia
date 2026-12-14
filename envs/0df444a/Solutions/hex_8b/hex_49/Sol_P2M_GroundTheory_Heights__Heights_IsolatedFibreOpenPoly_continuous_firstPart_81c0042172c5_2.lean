-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_IsolatedFibreOpenPoly_continuous_firstPart_81c0042172c5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:49.221436+00:00
-- url     : https://prove2.me/submissions/8e4a9d1c-22c5-43f4-a895-41267bc1a0f8

import Mathlib
import Definitions.hex_02.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedFibreOpen
import Definitions.hex_36.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedFibreOpenPoly
import Definitions.hex_0c.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PIsolatedFibreOpenPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Topology Filter Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.IsolatedFibreOpenPoly
variable {n d : ℕ}
theorem solution : Continuous (firstPart : (Fin (n + d) → ℂ) → Fin n → ℂ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
