-- Prove2me | solution 1 for GlobalTheory.T.exists_logOnePlus_kerTheta_deRhamPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:07:33.346569+00:00
-- url     : https://prove2.me/submissions/85086332-193a-43c6-9617-06b4c2bab07b

import Mathlib
import Definitions.hex_0a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlus
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlusStatement
import Theorems.hex_29.hex_71.Thm_GlobalTheory_Pst_LogExist_exists_isLogP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (w : Per.AinfP l), w ∈ Per.kerP l → ∃ u : Per.BdRp l, IsLogP w u := by
  first | exact @GlobalTheory.Pst.LogExist.exists_isLogP | exact GlobalTheory.Pst.LogExist.exists_isLogP | (intros; apply GlobalTheory.Pst.LogExist.exists_isLogP <;> assumption)
end _root_.GlobalTheory.T
