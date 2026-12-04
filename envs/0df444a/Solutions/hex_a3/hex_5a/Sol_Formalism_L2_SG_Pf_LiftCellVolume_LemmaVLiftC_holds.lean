-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LiftCellVolume.LemmaVLiftC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:25:24.598338+00:00
-- url     : https://prove2.me/submissions/c166d889-c6f6-41a3-a222-1ec6d95233d4

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_3e.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiTrivOut
import Definitions.hex_d5.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_NonRelCharCHolds
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_c7.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfFinal
import Definitions.hex_12.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaVLift
import Theorems.hex_fd.hex_17.Thm_Formalism_L2_SG_Pf_LiftCellVolume_lemmaVLiftC_of
import Theorems.hex_1b.hex_88.Thm_Formalism_L2_SG_TermOp_Vanish_rational_cocompact_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LiftCellVolume
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.Pf.LiftCellVolume
theorem _root_.solution {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
    (κ : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u) → ℕ) :
    Formalism.L2.SG.Pf.RowForm.LemmaVLiftC X Y u u' κ :=
  lemmaVLiftC_of Formalism.L2.SG.TermOp.Vanish.rational_cocompact_holds X Y u u' κ
end Formalism.L2.SG.Pf.LiftCellVolume
