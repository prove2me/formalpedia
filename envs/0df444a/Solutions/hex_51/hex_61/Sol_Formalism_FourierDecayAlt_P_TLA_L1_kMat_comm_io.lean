-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.kMat_comm_io
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:40:27.968381+00:00
-- url     : https://prove2.me/submissions/12bc7a80-aae9-4cc3-b54c-1bccbcd9893f

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_46.hex_ca.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kAlg_comm
import Theorems.hex_7d.hex_1e.Thm_Formalism_FourierDecayAlt_P_TLA_L1_io_comm
import Theorems.hex_c9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Fr10_io_comm
import Theorems.hex_c3.hex_30.Thm_Formalism_FourierDecayAlt_P_Fr3_io_comm
import Theorems.hex_96.hex_df.Thm_Formalism_FourierDecayAlt_P_Fr5_io_comm
import Theorems.hex_92.hex_45.Thm_Formalism_FourierDecayAlt_P_Fr7_io_comm
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_Fr8_io_comm
import Theorems.hex_5f.hex_61.Thm_Formalism_FourierDecayAlt_P_Fr9_io_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {s : A}
    (hs : ∀ Y, Commute (st.x Y) s) {M : SlopeTestRemainingChoices S A} (hM : kMat st M) : Commute M (io s) :=
  (io_comm fun i j => (kAlg_comm h hs (hM i j)).symm).symm
end Formalism.FourierDecayAlt.P.TLA.L1
