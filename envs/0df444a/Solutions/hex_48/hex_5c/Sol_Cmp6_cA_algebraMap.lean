-- Prove2me | solution 1 for Cmp6.cA_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:17:10.745487+00:00
-- url     : https://prove2.me/submissions/23d14b46-83f9-49bb-99d2-ecd41c9d8b0c

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Theorems.hex_f7.hex_bd.Thm_Cmp6_ainfMap_eq
import Theorems.hex_5c.hex_e1.Thm_Cmp6_acrisN_algebraMap_ainf
import Theorems.hex_dd.hex_0c.Thm_Cmp6_cA_apply
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap



set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (a : Reformulated.AutPerF.Ainf l (OC l)) :
    cA l (algebraMap (Reformulated.AutPerF.Ainf l (OC l)) (Reformulated.AutPerF.Acris l (OC l)) a) =
      algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) (Formalism.Per6.ainfMap l a) := by
  rw [cA_apply, Reformulated.AutPerF.Acris.map_algebraMap, ainfMap_eq]
  exact acrisN_algebraMap_ainf l _
end Cmp6
