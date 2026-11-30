-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_TorusIndex_proof_35dc5a1a5171
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:41:40.664013+00:00
-- url     : https://prove2.me/submissions/1d003f0e-0fd7-4185-9f10-417b0d02061a

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_5d.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PTorusIndex
import Theorems.hex_7f.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_fg_of_isNzFamily_3a8f58cd1349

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace TorusIndex
theorem _root_.solution (hA : EigenLatDifferent.Statement) (hB : DifferentLatIndex.Statement) :
    TorusIndex.Statement := by
  intro Em _ _ K _ _ ι hι N I ρ v hv s
  rw [hA Em K ι hι N I (fg_of_isNzFamily hv) s]
  exact hB Em K N I ρ v hv s
end TorusIndex
end GroundTheory.Heights₂.Heights.NineStatements
