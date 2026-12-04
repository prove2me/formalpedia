-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfBetaLim_thr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:35:10.22348+00:00
-- url     : https://prove2.me/submissions/015a4b86-b375-4679-80bd-b19685ac7aa1

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_98.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdBetaLim
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (R K Nn A : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K) (hN : 0 ≤ Nn)
    (h : 10 * (R + 1) ^ 4 * (Nn * (2 * R + K + 1) ^ 2 + (2 * R + K + 1) ^ 3) ≤ A) :
    2 * (K + R) * (R + 1) + 1 ≤ A ∧ (2 * R + K + 1) ^ 2 < A / (9 * (R + 1)) := by
  set n := 2 * R + K + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith
  have h4 : R + 1 ≤ (R + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hn3 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
  have a1 : (R + 1) * n ^ 2 ≤ (R + 1) ^ 4 * n ^ 3 := mul_le_mul h4 hn3 (by positivity) (by positivity)
  have a2 : (R + 1) ^ 4 * n ^ 3 ≤ (R + 1) ^ 4 * (Nn * n ^ 2 + n ^ 3) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg n]) (by positivity)
  have key : 10 * ((R + 1) * n ^ 2) ≤ A := by
    have e : 10 * (R + 1) ^ 4 * (Nn * n ^ 2 + n ^ 3) = 10 * ((R + 1) ^ 4 * (Nn * n ^ 2 + n ^ 3)) := by ring
    rw [e] at h
    linarith
  have hpos : 0 < (R + 1) * n ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hnn : n ≤ n ^ 2 := by nlinarith
    have b1 : 2 * (K + R) * (R + 1) + 1 ≤ 2 * n * (R + 1) := by rw [hn]; nlinarith
    have b2 : 2 * n * (R + 1) ≤ 2 * ((R + 1) * n ^ 2) := by nlinarith
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
end Formalism.FourierDecayAlt.P.CutBP
