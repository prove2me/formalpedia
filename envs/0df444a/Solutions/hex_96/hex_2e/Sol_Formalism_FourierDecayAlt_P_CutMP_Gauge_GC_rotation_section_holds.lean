-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.rotation_section_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:10:46.467974+00:00
-- url     : https://prove2.me/submissions/edadcf1e-7749-48fd-a0ba-46b1708b6bac

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRSec
import Theorems.hex_51.hex_c7.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_inv_of_UH
import Theorems.hex_4b.hex_28.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_UH_mul
import Theorems.hex_bf.hex_e1.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_UH_inv
import Theorems.hex_2b.hex_68.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dOne_UH
import Theorems.hex_d7.hex_a0.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dTwo_UH
import Theorems.hex_cc.hex_75.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_smul_one_UH
import Theorems.hex_e0.hex_2f.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_exp_zero_I
import Theorems.hex_92.hex_3a.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_exp_two_pi_I
import Theorems.hex_48.hex_47.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dOne_eq_one
import Theorems.hex_36.hex_89.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dTwo_eq_one
import Theorems.hex_e7.hex_04.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dOne_add
import Theorems.hex_21.hex_7b.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dTwo_add
import Theorems.hex_61.hex_bd.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_secB_rot
import Theorems.hex_a9.hex_cc.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dOne_fix_last
import Theorems.hex_7b.hex_34.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_dTwo_fix_last
import Theorems.hex_d0.hex_38.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_jV_smul__2c1c92f97477
import Theorems.hex_8a.hex_b3.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smul_one_mulVec__5ec8d7cd162d
import Theorems.hex_2d.hex_97.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_herm_smul_left__615f717f876f
import Theorems.hex_ce.hex_13.Thm_Formalism_FourierDecayAlt_P5_Rad_zetaL_last
import Theorems.hex_b0.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mul
import Theorems.hex_d9.hex_98.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_one
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_3f.hex_78.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_inv
import Theorems.hex_68.hex_b4.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_46.hex_d7.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Wb_emb_mul
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_86.hex_30.Thm_Formalism_FourierDecayAlt_P_TheSec_gA_spec
import Theorems.hex_b7.hex_cd.Thm_Formalism_FourierDecayAlt_P_TheSec_gB_spec
import Theorems.hex_61.hex_10.Thm_Formalism_FourierDecayAlt_P_TheSec_theSection_isSection
import Theorems.hex_74.hex_8e.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UH_mul
import Theorems.hex_99.hex_9c.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UWset_iff
import Theorems.hex_87.hex_b0.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mem_UWb
import Theorems.hex_30.hex_c2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mul
import Theorems.hex_51.hex_68.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mulVec_jV
import Theorems.hex_d5.hex_a2.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_one
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart
import Theorems.hex_10.hex_32.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_sec_vec
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_53.hex_e1.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_left__bcf36eb50b87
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val


section
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.GTRRSecH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
section block
variable {k : ℕ}
end block
end Formalism.FourierDecayAlt.P.GTRRSecH
namespace Formalism.FourierDecayAlt.P.GTRRSecH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
section block2
variable {k : ℕ}
end block2
end Formalism.FourierDecayAlt.P.GTRRSecH
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.GTRRSecH
private theorem herm_Hb_self_eq_ofReal_re {k : ℕ} (u : Fin (k + 1) → ℂ) :
    herm (Hb k) u u = ((herm (Hb k) u u).re : ℂ) := by
  have h : herm (Hb k) u u =
      ∑ j, (((if j = Fin.last k then (-1 : ℝ) else 1) * Complex.normSq (u j) : ℝ) : ℂ) := by
    simp only [herm, Hb, dotProduct, mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    split_ifs <;> push_cast <;> ring
  rw [h, ← Complex.ofReal_sum, Complex.ofReal_re]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
end
end

set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.GTRRSecH
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTRRSec := by
  intro k r z z' hk hz hz' hT hT'
  have hzj : jV k r (wbPart k r z) = z := jV_wbPart hz
  have hzj' : jV k r (wbPart k r z') = z' := jV_wbPart hz'
  have haa : herm (Hb k) (wbPart k r z) (wbPart k r z) = -↑(Tz k r z) := by
    rw [herm_Hb_self_eq_ofReal_re]
    simp only [Tz]
    conv_rhs => rw [← hzj, herm_jV]
    push_cast
    ring
  have hbb : herm (Hb k) (wbPart k r z') (wbPart k r z') = -↑(Tz k r z') := by
    rw [herm_Hb_self_eq_ofReal_re]
    simp only [Tz]
    conv_rhs => rw [← hzj', herm_jV]
    push_cast
    ring
  obtain ⟨hAU, hAv⟩ := gA_spec k hT haa
  obtain ⟨hBU, hBv⟩ := gB_spec k hT' hbb
  have hA : gA k (wbPart k r z) (Tz k r z) ∈ UH (Hb k) := hAU
  have hB : gB k (wbPart k r z') (Tz k r z') ∈ UH (Hb k) := hBU
  obtain ⟨hA1, hA2⟩ := inv_of_UH hA
  obtain ⟨hB1, hB2⟩ := inv_of_UH hB
  have hsec := theSection_isSection k r z z' hk hz hz' hT hT'
  refine ⟨fun φ => ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun φ ψ => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (UWset_iff hz _).2 ⟨_, Formalism.FourierDecayAlt.P.GTRRSecH.UH_mul (Formalism.FourierDecayAlt.P.GTRRSecH.UH_mul hA (dOne_UH φ)) (UH_inv hA), ?_, rfl⟩
    have hinv : (gA k (wbPart k r z) (Tz k r z))⁻¹ *ᵥ wbPart k r z =
        (↑√(Tz k r z) : ℂ) • Pi.single (Fin.last k) 1 := by
      calc (gA k (wbPart k r z) (Tz k r z))⁻¹ *ᵥ wbPart k r z
          = (gA k (wbPart k r z) (Tz k r z))⁻¹ *ᵥ (gA k (wbPart k r z) (Tz k r z) *ᵥ
              ((↑√(Tz k r z) : ℂ) • Pi.single (Fin.last k) 1)) := by rw [hAv]
        _ = (↑√(Tz k r z) : ℂ) • Pi.single (Fin.last k) 1 := by rw [mulVec_mulVec, hA1, one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hinv, dOne_fix_last, hAv]
  · refine (UWset_iff hz' _).2 ⟨_, Formalism.FourierDecayAlt.P.GTRRSecH.UH_mul (Formalism.FourierDecayAlt.P.GTRRSecH.UH_mul (UH_inv hB) (dTwo_UH φ)) hB, ?_, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, hBv, dTwo_fix_last hk, ← hBv, mulVec_mulVec, hB1, one_mulVec]
  · simp only [hL]
    rw [dOne_eq_one exp_zero_I, Matrix.mul_one, hA2, emb_one]
  · simp only [hR]
    rw [dTwo_eq_one exp_zero_I, Matrix.mul_one, hB1, emb_one]
  · simp only [hL]
    rw [dOne_eq_one exp_two_pi_I, Matrix.mul_one, hA2, emb_one]
  · simp only [hR]
    rw [dTwo_eq_one exp_two_pi_I, Matrix.mul_one, hB1, emb_one]
  · simp only [hL]
    rw [← emb_mul, dOne_add]
    congr 1
    set A := gA k (wbPart k r z) (Tz k r z)
    calc A * (dOne k φ * dOne k ψ) * A⁻¹ = A * dOne k φ * (A⁻¹ * A) * dOne k ψ * A⁻¹ := by
          rw [hA1]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = A * dOne k φ * A⁻¹ * (A * dOne k ψ * A⁻¹) := by simp only [Matrix.mul_assoc]
  · simp only [hR]
    rw [← emb_mul, dTwo_add]
    congr 1
    set B := gB k (wbPart k r z') (Tz k r z')
    calc B⁻¹ * (dTwo k φ * dTwo k ψ) * B = B⁻¹ * dTwo k φ * (B * B⁻¹) * dTwo k ψ * B := by
          rw [hB2]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = B⁻¹ * dTwo k φ * B * (B⁻¹ * dTwo k ψ * B) := by simp only [Matrix.mul_assoc]
  · intro φ g hg
    obtain ⟨μ, _, _, rfl⟩ := (UWset_iff hz' g).1 hg
    simp only [zc]
    rw [← emb_mul, ← emb_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · intro ζ hζ φ
    have hSU : theSection k r z z' ζ ∈ UH (Hb k) := (hsec.2 ζ hζ).1
    refine ⟨?_, ?_⟩
    · simp only [NF.muZ, zc, hL, hR]
      rw [← emb_mul, show theSection k r z z' ζ = theSecB k (wbPart k r z) (wbPart k r z') (Tz k r z) (Tz k r z') ζ from rfl,
        secB_rot hk hA hB ζ φ, emb_mul, emb_mul]
      rfl
    · intro c hc
      have hprod : NF.muZ k r (theSection k r z z') ζ * zc k r φ =
          embWb k r (theSection k r z z' ζ * (Complex.exp ((φ : ℂ) * Complex.I) • 1)) := by
        simp only [NF.muZ, zc]
        rw [emb_mul]
      refine ⟨hc, ?_, ?_⟩
      · rw [hprod]
        obtain ⟨hU, hfix⟩ := emb_mem_UWb (r := r) (Formalism.FourierDecayAlt.P.GTRRSecH.UH_mul hSU (smul_one_UH φ))
        exact ⟨hU, fun a _ => hfix a⟩
      · show 0 < Q.GGl k r z z' _
        simp only [Q.GGl]
        rw [Formalism.FourierDecayAlt.P5.Rad.zetaL_last]
        have hv : (NF.muZ k r (theSection k r z z') ζ * zc k r φ) *ᵥ z' =
            Complex.exp ((φ : ℂ) * Complex.I) • (embWb k r (theSection k r z z' ζ) *ᵥ z') := by
          rw [← mulVec_mulVec]
          simp only [NF.muZ, zc]
          conv_lhs => rw [← hzj', emb_mulVec_jV, smul_one_mulVec', jV_smul', hzj']
          rw [mulVec_smul]
        rw [hv, herm_smul_left', (sec_vec hz hz' hsec hζ).2.2, Complex.normSq_mul]
        have h1 : Complex.normSq (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
          norm_num
        rw [h1, one_mul]
        linarith
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
