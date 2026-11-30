-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.commute_level_zero_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:48:42.550494+00:00
-- url     : https://prove2.me/submissions/22e9007c-3a16-4893-9375-49a39b54d6de

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_51.hex_61.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_comm_io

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
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) (Y : ℂ) {M : SlopeTestRemainingChoices S A} (hM : kMat st M) :
    Commute M (io (L.l0 Y)) :=
  kMat_comm_io h (fun Y' => by
    unfold LevelData.l0
    exact ((h.x_nab Y').neg_right).sub_right ((show Commute (st.x Y') (algebraMap ℂ A (Y + 1 / 2)) from
      (Algebra.commutes _ _).symm).mul_right
      ((h.x_fn Y' _ (by simp [zfns])).mul_right (h.x_fn Y' _ (by simp [zfns]))))) hM
end Formalism.FourierDecayAlt.P.TLA.L1
