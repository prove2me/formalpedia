-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceLastLevel.block_embedding_skew_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T20:29:41.18781+00:00
-- url     : https://prove2.me/submissions/8800db5a-2c1a-42c8-be7c-a2ce8e6d6406

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Theorems.hex_0e.hex_e4.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_tr_castW_mul
import Theorems.hex_e6.hex_7f.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_tr_castW_ct
import Theorems.hex_45.hex_c3.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_tr_hb_eq
import Theorems.hex_a7.hex_07.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_tr_castW_zero
import Theorems.hex_25.hex_8e.Thm_Formalism_FourierDecayAlt_P_B2x3_EmT_Hpk
import Theorems.hex_df.hex_b0.Thm_Formalism_FourierDecayAlt_P_B2x3_EmT_conjT
import Theorems.hex_d8.hex_bc.Thm_Formalism_FourierDecayAlt_P_B2x3_Em_conjT
import Theorems.hex_9f.hex_60.Thm_Formalism_FourierDecayAlt_P_B2x3_Hpk_Em
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceLastLevel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.SliceLastLevel
theorem _root_.solution {Y : B.Mat k 0} (hY : B.inLie k 0 Y) : B.inLie k r (emb0 k r Y) := by
  have hY' : Yᴴ * Hpk k 0 + Hpk k 0 * Y = 0 := hY
  have hc : (castW Y)ᴴ * Hb k + Hb k * castW Y = 0 := by
    rw [tr_hb_eq, tr_castW_ct, ← tr_castW_mul, ← tr_castW_mul, ← tr_castW_add, hY', tr_castW_zero]
  show (emb0 k r Y)ᴴ * Hpk k r + Hpk k r * emb0 k r Y = 0
  rw [levelEmbed_eq_conj_cast, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, P.B2x3.EmT_conjT, P.B2x3.Em_conjT]
  calc P.B2x3.Em k r * ((castW Y)ᴴ * (P.B2x3.Em k r)ᵀ) * Hpk k r +
        Hpk k r * (P.B2x3.Em k r * castW Y * (P.B2x3.Em k r)ᵀ)
      = P.B2x3.Em k r * (castW Y)ᴴ * ((P.B2x3.Em k r)ᵀ * Hpk k r) +
        (Hpk k r * P.B2x3.Em k r) * castW Y * (P.B2x3.Em k r)ᵀ := by simp only [Matrix.mul_assoc]
    _ = P.B2x3.Em k r * ((castW Y)ᴴ * Hb k + Hb k * castW Y) * (P.B2x3.Em k r)ᵀ := by
        rw [P.B2x3.EmT_Hpk, P.B2x3.Hpk_Em]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hc, Matrix.mul_zero, Matrix.zero_mul]
end Formalism.FourierDecayAlt.P.SliceLastLevel
