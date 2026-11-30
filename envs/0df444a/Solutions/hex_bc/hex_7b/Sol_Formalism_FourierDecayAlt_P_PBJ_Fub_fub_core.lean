-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.fub_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:05:27.636711+00:00
-- url     : https://prove2.me/submissions/3a21d742-ecac-477a-bc4d-8d66c8b23708

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_2c.hex_fb.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_zj_split
import Theorems.hex_04.hex_a7.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_psiH_split
import Theorems.hex_39.hex_30.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_xiE_apply
import Theorems.hex_b5.hex_f3.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_xiE_mp
import Theorems.hex_45.hex_40.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_sfXiH
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_da.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_psiH_split
import Theorems.hex_bf.hex_ad.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_xiE_apply
import Theorems.hex_93.hex_32.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_xiE_mp
import Theorems.hex_d9.hex_48.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_zj_split
import Theorems.hex_94.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_zj_zero
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (β : ℂ) (σh : Equiv.Perm (Fin p)) (dh : Fin p → ℂ) (σb : Equiv.Perm (Fin s)) (db : Fin s → ℂ)
    (Ψ : G.Mat (p + s) → V)
    (hint : Integrable (fun η : U.XiH (p + s) 0 (sigQ σh σb) =>
      U.psiH β (sigQ σh σb) η • Ψ (U.ZjH (p := p + s) (s := 0) (sigQ σh σb) (dQ dh db) η (fun x => x.elim0)))
      (U.muXiH (p + s) 0 (sigQ σh σb))) :
    U.PhiTop (p := p + s) (s := 0) β (sigQ σh σb) (dQ dh db) Ψ (fun x => x.elim0) =
      U.PhiTop (p := s) (s := 0) β σb db (U.PhiTop (p := p) (s := s) β σh dh Ψ) (fun x => x.elim0) := by
  let g : U.XiH p s σh × U.XiH s 0 σb → V := fun y =>
    U.psiH β σb y.2 • (U.psiH β σh y.1 •
      Ψ (U.ZjH (p := p) (s := s) σh dh y.1 (U.ZjH (p := s) (s := 0) σb db y.2 (fun x => x.elim0))))
  have hfg : (fun η : U.XiH (p + s) 0 (sigQ σh σb) =>
      U.psiH β (sigQ σh σb) η • Ψ (U.ZjH (p := p + s) (s := 0) (sigQ σh σb) (dQ dh db) η (fun x => x.elim0))) =
      g ∘ xiE σh σb := by
    funext η
    obtain ⟨⟨a0, b0⟩, v, u⟩ := η
    rw [Function.comp_apply, xiE_apply]
    simp only [g, U.ZjH, Dx2.SL.zj_zero]
    rw [zj_split σh σb dh db v u, psiH_split σh σb β a0 b0 (Dx2.SL.uniqueT s).toInhabited.default v u, mul_comm]
    exact (smul_smul _ _ _).symm
  have hΦ := xiE_mp σh σb
  have s1 := sfXiH p s σh
  have s2 := sfXiH s 0 σb
  have hg : Integrable g ((volume : Measure (U.XiH p s σh)).prod (volume : Measure (U.XiH s 0 σb))) := by
    have := hint
    rw [hfg] at this
    exact (hΦ.integrable_comp_emb (xiE σh σb).measurableEmbedding).mp this
  have hL : U.PhiTop (p := p + s) (s := 0) β (sigQ σh σb) (dQ dh db) Ψ (fun x => x.elim0) =
      ∫ y, g y ∂((volume : Measure (U.XiH p s σh)).prod (volume : Measure (U.XiH s 0 σb))) := by
    unfold U.PhiTop
    rw [show U.muXiH (p + s) 0 (sigQ σh σb) = volume from rfl, hfg]
    exact hΦ.integral_comp' g
  rw [hL, MeasureTheory.integral_prod_symm g hg]
  unfold U.PhiTop
  rw [show U.muXiH s 0 σb = volume from rfl]
  congr 1
  funext y
  simp only [g]
  rw [integral_smul]
  rfl
end Formalism.FourierDecayAlt.P.PBJ.Fub
