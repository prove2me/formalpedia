-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_proof_e87766bbf6f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:44:11.677152+00:00
-- url     : https://prove2.me/submissions/6d4854f1-2593-47a1-89ca-42a322a61254

import Mathlib
import Definitions.hex_8a.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSHProps
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_6d.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSHProps
import Theorems.hex_fc.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_isSemipositiveRel_3309ca99517f
import Theorems.hex_3b.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_isConjInvariantH_c5973848c133
import Theorems.hex_05.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSHProps_monomialsBounded_90c6563a6f97
import Theorems.hex_db.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_isOpen_noZeroBlock_d982401b3f8e
import Theorems.hex_1a.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_leviForm_phi_nonneg_f9953347f1be
import Theorems.hex_63.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvariantLevi_levi_Phi_d5cfcffc1145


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi (sqSum)
open GroundTheory.Heights₂.Heights.Inter.TorusInvariantLevi (levi_Phi leviForm_phi_nonneg isOpen_noZeroBlock blk)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ScaledFSHProps
theorem _root_.solution : ScaledFSHProps.Statement := fun _ _ _ _ P P0 =>
  ⟨ScaledFSHProps.isSemipositiveRel P0 P, ScaledFSHProps.isConjInvariantH, ScaledFSHProps.monomialsBounded P⟩
end ScaledFSHProps
end GroundTheory.Heights₂.Heights.HilbertSamuel
