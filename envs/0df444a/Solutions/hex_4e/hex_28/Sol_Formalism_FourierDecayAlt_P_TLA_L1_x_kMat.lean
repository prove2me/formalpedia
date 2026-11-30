-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.x_kMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:24.44346+00:00
-- url     : https://prove2.me/submissions/d0fa3055-7756-46ab-b803-e20d898ef57f

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_f0.hex_85.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_mul
import Theorems.hex_ed.hex_df.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_smul
import Theorems.hex_fb.hex_72.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_one
import Theorems.hex_76.hex_d3.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_zero
import Theorems.hex_51.hex_f0.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_io
import Theorems.hex_84.hex_52.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_ins
import Theorems.hex_4a.hex_ea.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_of
import Theorems.hex_b2.hex_7a.Thm_Formalism_FourierDecayAlt_P_TLA_L1_x_mem
import Theorems.hex_57.hex_d2.Thm_Formalism_FourierDecayAlt_P_TLA_L1_xi_mem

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
theorem _root_.solution (L : LevelData A r) (st : Start A) (w : List (Letter ℂ S)) :
    (∀ Y : ℂ, star Y = Y → kMat st ((ofWord L st w).x Y)) ∧
      (∀ Y ∈ st.inv, star Y = Y → kMat st ((ofWord L st w).xi Y)) := by
  induction w with
  | nil => exact ⟨fun Y hY => kMat_io (x_mem st hY), fun Y hY hr => kMat_io (xi_mem st hY hr)⟩
  | cons l w ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd : ∀ c : ℂ, ∀ i j, kMat st ((!![c • (1 : SlopeTestRemainingChoices S A), 0; 0, 1] : M2 (SlopeTestRemainingChoices S A)) i j) := fun c =>
      kMat_of (kMat_smul c kMat_one) kMat_zero kMat_zero kMat_one
    by_cases hp : l.plus
    · have e : ofWord L st (l :: w) = (ofWord L st w).plus L l.intersection_update_fsHerm_neg_one l.pt := by simp [ofWord, hp]
      rw [e]
      exact ⟨fun Y hY => kMat_mul (h1 Y hY) (kMat_ins _ (hd _)), fun Y hY hr => kMat_mul (h2 Y hY hr) (kMat_ins _ (hd _))⟩
    · have e : ofWord L st (l :: w) = (ofWord L st w).minus L l.intersection_update_fsHerm_neg_one l.pt := by simp [ofWord, hp]
      rw [e]
      exact ⟨fun Y hY => kMat_mul (h1 Y hY) (kMat_ins _ (hd _)), fun Y hY hr => kMat_mul (h2 Y hY hr) (kMat_ins _ (hd _))⟩
end Formalism.FourierDecayAlt.P.TLA.L1
