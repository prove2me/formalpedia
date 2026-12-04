-- Prove2me | solution 1 for Formalism.L2.SG.Pf.noCofinite_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:55.714263+00:00
-- url     : https://prove2.me/submissions/a727e01e-b04a-493a-bf65-8d7ce81cfbbc

import Mathlib
import Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
import Definitions.hex_db.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStepPf
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipFinal
import Theorems.hex_e8.hex_bf.Thm_Formalism_L2_SG_Pf_noCocompactC_holds
import Theorems.hex_0a.hex_8e.Thm_Formalism_L2_SG_Pf_UnipB_ninf_closed
import Theorems.hex_5a.hex_d2.Thm_Formalism_L2_SG_Pf_haarOnSet_isHaar_inst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) : NOCofinite X u := by
  obtain ⟨C, hC, hcov⟩ := noCocompactC_holds D X u
  have hfin := (haarOnSet_isHaar_inst X.B.I (NinfSub X.eR (X.zR u)) (UnipB.ninf_closed X u) (X.muN u)
    (X.muN_haar u)).2.1
  exact ⟨C, hC.isClosed.measurableSet, hfin C hC, hcov⟩
end Formalism.L2.SG.Pf
