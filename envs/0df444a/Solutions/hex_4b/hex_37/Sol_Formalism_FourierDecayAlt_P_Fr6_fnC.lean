-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.fnC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:40:58.968366+00:00
-- url     : https://prove2.me/submissions/22093f93-f060-4f57-bfb7-87c7de7fb9d6

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_13.hex_31.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG
import Theorems.hex_44.hex_d6.Thm_Formalism_FourierDecayAlt_P_Fr6_mGi
import Theorems.hex_e9.hex_ca.Thm_Formalism_FourierDecayAlt_P_Fr6_io_smul
import Theorems.hex_93.hex_6a.Thm_Formalism_FourierDecayAlt_P_Wd2_io_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution (L : LevelData A r) {y : SlopeTestRemainingChoices S A} (h : ∀ g ∈ zfns L, Commute y (io g)) :
    y * kapL L = kapL L * y ∧ y * io (L.ζb * L.GGi) = io (L.ζb * L.GGi) * y ∧
      y * (io L.ζbi * io L.GG) = io L.ζbi * io L.GG * y ∧ y * tz L = tz L * y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold kapL
    rw [io_mul, io_mul]
    exact (((h _ (mζb L)).mul_right (h _ (mζi L))).mul_right (h _ (mGi L))).eq
  · rw [io_mul]
    exact ((h _ (mζb L)).mul_right (h _ (mGi L))).eq
  · exact ((h _ (mζbi L)).mul_right (h _ (mG L))).eq
  · unfold tz
    rw [io_smul]
    exact ((h _ (mζbi L)).smul_right L.TT).eq
end Formalism.FourierDecayAlt.P.Fr6
