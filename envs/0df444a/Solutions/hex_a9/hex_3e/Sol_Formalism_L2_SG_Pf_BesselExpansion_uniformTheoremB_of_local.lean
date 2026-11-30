-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.uniformTheoremB_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:09:25.159737+00:00
-- url     : https://prove2.me/submissions/e79fdda2-dab9-40b7-9fed-fa7d7929d4ed

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Theorems.hex_11.hex_c4.Thm_Formalism_L2_SG_Pf_BesselExpansion_bpRealS_of_loc
import Theorems.hex_ca.hex_7f.Thm_Formalism_L2_SG_Pf_BesselExpansion_onePlaceR_of_expS
import Theorems.hex_55.hex_75.Thm_Formalism_MainNotions_RotatedPoints_weighted_bound_rotated_of_one_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution (h : BesselExpansionLocal) : WeightedBoundRotatedUniform := by
  intro Aw Ch hAw
  obtain ⟨C1, C2, CA, Cinf, Cg₀, h2, H⟩ := h Aw Ch hAw
  refine ⟨2 * C1 + (C2 + (3 + Ch) * CA) + 6, Cg₀, fun Cg hCg D => ?_⟩
  obtain ⟨dist', A, hA, hQ, hB⟩ := H Cg hCg D
  have hCg2 : 2 ≤ Cg := le_trans h2 hCg
  exact weighted_bound_rotated_of_one_place hCg2 (onePlaceR_of_expS hCg2 hQ (bpRealS_of_loc hCg2 (by norm_num) hA hB))
end Formalism.L2.SG.Pf.BesselExpansion
