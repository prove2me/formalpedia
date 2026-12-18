-- Prove2me | solution 1 for Formalism.SlopeId.muTu_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:32.083235+00:00
-- url     : https://prove2.me/submissions/569ba75b-7dc9-4ec8-a863-1a4395fed236

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_c6.hex_50.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeWire
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_29.hex_c4.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_LinkedMeasures_SlopeId
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_78.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_trans
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_51.hex_b1.Thm_Formalism_MainNotions_J_scale_rpow_le_self_of_le_one
import Theorems.hex_a4.hex_87.Thm_Formalism_MainNotions_J_th_bounds
import Theorems.hex_2b.hex_51.Thm_Formalism_MainNotions_J_xn_le_Xpp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2a.hex_c0.Thm_PI_PadicCongruence_ModP_trans
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.SlopeId
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
namespace Formalism.SlopeId
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : Formalism.MainNotions.TuSize Fm) : J.MuTu Fm := by
  obtain ⟨x0, h⟩ := h
  refine ⟨2 * |Fm.CTu|, x0, fun x hx i u => ?_⟩
  refine ((h x hx i).2 u).trans ?_
  have hb := J.th_bounds (Fm.L x i)
  have hL1 : (Fm.L x i).sc.L ≤ (Fm.L x i).sc.x := by
    unfold Scale.L
    exact J.scale_rpow_le_self_of_le_one _ (by linarith [hb.1, hb.2.1])
  have hL0 : 0 ≤ (Fm.L x i).sc.L := Real.rpow_nonneg (zero_lt_one.trans (Fm.L x i).sc.one_lt_alt).le _
  have hm : ((Fm.D x i).R.m : ℝ) ≤ 2 * (Fm.D x i).R.n := by
    have := (Fm.D x i).R.m_le_f
    unfold Ranks.n
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ (Fm.D x i).R.m := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (Fm.D x i).R.n := Nat.cast_nonneg _
  have hX := J.xn_le_Xpp (Fm.L x i).sc (Fm.D x i).R
  have hmL : ((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L ≤ 2 * (Fm.L x i).sc.X'' (Fm.D x i).R.n := by
    calc ((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L ≤ (2 * (Fm.D x i).R.n) * (Fm.L x i).sc.x :=
          mul_le_mul hm hL1 hL0 (by positivity)
      _ = 2 * ((Fm.L x i).sc.x * (Fm.D x i).R.n) := by ring
      _ ≤ 2 * (Fm.L x i).sc.X'' (Fm.D x i).R.n := by linarith
  calc Fm.CTu * (Fm.D x i).R.m * (Fm.L x i).sc.L = Fm.CTu * (((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L) := by ring
    _ ≤ |Fm.CTu| * (((Fm.D x i).R.m : ℝ) * (Fm.L x i).sc.L) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hm0 hL0)
    _ ≤ |Fm.CTu| * (2 * (Fm.L x i).sc.X'' (Fm.D x i).R.n) := mul_le_mul_of_nonneg_left hmL (abs_nonneg _)
    _ = 2 * |Fm.CTu| * (Fm.L x i).sc.X'' (Fm.D x i).R.n := by ring
end Formalism.SlopeId
