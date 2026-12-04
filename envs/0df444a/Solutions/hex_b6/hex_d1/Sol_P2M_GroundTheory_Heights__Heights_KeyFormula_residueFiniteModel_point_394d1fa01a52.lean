-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_residueFiniteModel_point_394d1fa01a52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:27:30.219456+00:00
-- url     : https://prove2.me/submissions/aeacf5fb-f728-4875-8795-e2f6d129fdee

import Mathlib
import Definitions.hex_ca.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ResidueChartModel
import Definitions.hex_5e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_RigSymFormTauIIsBasisOf
import Definitions.hex_57.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ResidueFiniteModel
import Theorems.hex_78.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_pointX_isBasisOf_17e40af1f27a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open RigSymForm
namespace GroundTheory.Heights₂.Heights.KeyFormula
theorem _root_.solution :
    3 ≤ 3 ∧ pointForm.IsBasisOf 3 pointX ∧ 0 < 3 ∧ Nonempty (ResidueChartModel pointForm 3 0 pointX) :=
  ⟨le_rfl, pointX_isBasisOf, by norm_num, ⟨pointChartModel⟩⟩
end GroundTheory.Heights₂.Heights.KeyFormula
