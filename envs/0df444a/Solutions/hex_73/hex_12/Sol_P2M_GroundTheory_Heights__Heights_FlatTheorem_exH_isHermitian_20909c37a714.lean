-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_exH_isHermitian_20909c37a714
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:49:03.071854+00:00
-- url     : https://prove2.me/submissions/4e6656f1-231a-47cd-ba36-e6b18ccf82ed

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open Matrix NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
theorem _root_.solution : exH.IsHermitian := by
  rw [exH, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp
end GroundTheory.Heights₂.Heights.FlatTheorem
