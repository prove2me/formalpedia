-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.indexTransferC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:24:26.763759+00:00
-- url     : https://prove2.me/submissions/b95a920f-ee6c-4b9f-89d3-c93dffa5640c

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_f3.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPf
import Definitions.hex_9e.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDensePf
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_79.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolIndexPf
import Theorems.hex_0d.hex_d0.Thm_Formalism_L2_SG_Pf_IdMeet_relIndex_eq_of_dense
import Theorems.hex_c9.hex_25.Thm_Formalism_L2_SG_Pf_IdMeet_mem_RcS
import Theorems.hex_cb.hex_5d.Thm_Formalism_L2_SG_Pf_IdMeet_relIndex_gc
import Theorems.hex_fe.hex_0f.Thm_Formalism_L2_SG_Pf_IdMeet_relIndex_uc_ne_zero
import Theorems.hex_dd.hex_c4.Thm_Formalism_L2_SG_Pf_IdMeet_dense_uc
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution : IndexTransferC := by
  intro D X u hK g h
  set c := (g : X.B.I.Gf) * X.xu u
  set c' := (h : X.B.I.Gf) * X.xu u
  have hle : (RcS X u hK c).map (MonoidHom.snd _ _) ≤ UcS X u hK c := by
    rintro _ ⟨s, hs, rfl⟩
    exact ((mem_RcS X u hK c s).1 hs).2.2
  refine ⟨?_, relIndex_uc_ne_zero X u hK c c'⟩
  rw [relIndex_gc X u hK c c']
  exact relIndex_eq_of_dense hle (dense_uc X u hK c c')
end Formalism.L2.SG.Pf.IdMeet
