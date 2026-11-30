-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.chars_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:28:30.307277+00:00
-- url     : https://prove2.me/submissions/4177c143-aa19-4962-acee-43835971cbc9

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_88.hex_59.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_upper_mulVec_last
import Theorems.hex_e3.hex_b8.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_subSum_one
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_12.hex_be.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_psi_add
import Theorems.hex_a9.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_supS_superSum
import Theorems.hex_6c.hex_5a.Thm_Formalism_FourierDecayAlt_P_G4_subSum_blk
import Theorems.hex_c1.hex_e2.Thm_Formalism_FourierDecayAlt_P_G4_superSum_blk
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution (β : ℂ) (n : ℕ) (a : Fin 1 → Fin n → ℂ) (b : Fin n → Fin 1 → ℂ) (u : G.UT n → ℂ) :
    G.psi β (U.supS (G.upper u) + U.cornerA a + U.cornerB b) =
      G.psi β (G.subSum (G.lowRow (a 0))) *
        G.psi β (G.superSum (G.blk (G.upper u) (G.upper u *ᵥ fun i => b i 0) 0 1)) := by
  rw [← Dx2.SL.psi_add]
  congr 1
  cases n with
  | zero => simp [U.supS, U.cornerA, U.cornerB, G.subSum, G.superSum]
  | succ m =>
    unfold G.lowRow
    rw [G4.subSum_blk, G4.superSum_blk, subSum_one, upper_mulVec_last, ← Dx2.SL.supS_superSum]
    have hA : U.cornerA a = a 0 (Fin.last m) := by
      unfold U.cornerA
      rw [dif_pos ⟨by norm_num, by omega⟩]
      congr 1
    have hB : U.cornerB b = b (Fin.last m) 0 := by
      unfold U.cornerB
      rw [dif_pos ⟨by norm_num, by omega⟩]
      congr 1
    rw [hA, hB]
    ring
end Formalism.FourierDecayAlt.P.PBJ.Om
