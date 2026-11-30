-- Prove2me | solution 1 for GlobalTheory.T.exists_common_sublattice_small_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:07.570129+00:00
-- url     : https://prove2.me/submissions/e7891507-9fc1-42f8-8728-15b6642d05b3

import Mathlib
import Definitions.hex_8b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDet
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_03.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonSublatticeSmallDetStatement
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_LoopC_CommonSub_main
import Theorems.hex_b4.hex_d7.Thm_GlobalTheory_LoopC_DetCard_main
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (L M A' A'' B' B'' : LatW D), IsPosDef (D.sp.X 0).hT → L.FG → Formalism.HermitianLatticesTheory.IsIntegralLat (D.sp.X 0).hT L → M ≤ A' → M ≤ A'' → A' ≤ L → A'' ≤ L → B' ≤ A' → B'' ≤ A'' → rkW D B' = rkW D A' → rkW D B'' = rkW D A'' → ∃ P : LatW D, P ≤ M ∧ P ≤ B' ∧ P ≤ B'' ∧ rkW D P = rkW D M ∧ detW D P ≤ detW D M * (idxW D A' B' : ℝ) * (idxW D A'' B'' : ℝ) := by
  first | exact @GlobalTheory.LoopC.CommonSub.main | exact GlobalTheory.LoopC.CommonSub.main | (intros; apply GlobalTheory.LoopC.CommonSub.main <;> assumption)
end _root_.GlobalTheory.T
