-- Prove2me | solution 1 for GlobalTheory.Core.Rk.ramShare_of_trueD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:49.69886+00:00
-- url     : https://prove2.me/submissions/839c5e1b-1bc8-42fc-9fec-3cf9f32382d3

import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotInhAbsOfGamLe
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_aa.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeLineRamifiedFormula
import Definitions.hex_6b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamShareOfFreeT
import Theorems.hex_3b.hex_bc.Thm_GlobalTheory_Core_Rk_ramShare_of_freeT
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_84.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_freeT_0
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0
import Theorems.hex_aa.hex_bb.Thm_GlobalTheory_Core_Rk_Pts_EvAll_some
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_85.hex_91.Thm_GlobalTheory_Core_Rk_TrueE_elim
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S GlobalTheory.Core.Rk
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
namespace GlobalTheory.Core.Rk
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hD : TrueD D) : RamShare D u :=
  TrueD.elim (Q := fun D => ∀ u : D.what₂.Word, RamShare D u)
    (fun _ _ _ _ _ w u => ramShare_of_freeT (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.freeT_0 (w.C.forms u).to0).some) hD u
end GlobalTheory.Core.Rk
