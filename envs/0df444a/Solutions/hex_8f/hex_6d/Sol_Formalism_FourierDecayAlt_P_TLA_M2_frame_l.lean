-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.frame_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:43:58.449308+00:00
-- url     : https://prove2.me/submissions/71cb99de-318c-4f90-a21b-f0511610250e

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_f8.hex_c6.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_mul
import Theorems.hex_4d.hex_29.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_add
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_4c.hex_b9.Thm_Formalism_FourierDecayAlt_P_Fr6_io_add
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_0c.hex_ff.Thm_Formalism_FourierDecayAlt_P_Fr9_io_add
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) (st : Start A) (Y : ℂ) :
    (st.frame : FrameData S A).l L Y = io (L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y) := by
  show io (L.l0 Y) + kapL L * io (st.ee Y) = io (L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y)
  unfold kapL
  rw [io_add, io_mul (L.ζb * L.ζi * L.GGi) (st.ee Y)]
end Formalism.FourierDecayAlt.P.TLA.M2
