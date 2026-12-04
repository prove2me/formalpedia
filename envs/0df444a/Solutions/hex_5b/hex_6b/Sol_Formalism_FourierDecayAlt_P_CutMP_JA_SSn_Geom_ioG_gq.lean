-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.ioG_gq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:41:35.097604+00:00
-- url     : https://prove2.me/submissions/fa03bedd-cf15-40df-b5cc-ab1e0c0637d0

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_23.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_prWv_eq
import Theorems.hex_77.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_gq_wb
import Theorems.hex_e6.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_jV_inWb
import Theorems.hex_ce.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_gq_wq
import Theorems.hex_18.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_embedded_inverse_mul_vec
import Theorems.hex_91.hex_56.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_PpG_gq
import Theorems.hex_b0.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_unitH_eq
import Theorems.hex_cc.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_u_perp
import Theorems.hex_40.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_UH
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ac.hex_f3.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_UH
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_e0.hex_45.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_bigCell_mulVec_jV
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_dd.hex_f3.Thm_Formalism_QuantumDeterminants_big_cell_mem_holds
import Theorems.hex_5f.hex_cb.Thm_PI_UnitaryGroupMassFormula_GsFr_Lm_mulVec
import Theorems.hex_00.hex_a5.Thm_PI_UnitaryGroupMassFormula_GsFr_Phi_mulVec
import Theorems.hex_2c.hex_df.Thm_PI_UnitaryGroupMassFormula_GsFr_Wsp_smul
import Theorems.hex_1b.hex_d6.Thm_PI_UnitaryGroupMassFormula_GsFr_Wsp_sub
import Theorems.hex_01.hex_f0.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_X
import Theorems.hex_6b.hex_75.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_last
import Theorems.hex_a5.hex_ab.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_prW_r
import Theorems.hex_f9.hex_24.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_wb_X
import Theorems.hex_f4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_mem
import Theorems.hex_4d.hex_cd.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_of_mem
import Theorems.hex_cb.hex_71.Thm_PI_UnitaryGroupMassFormula_GsFr_wb_hi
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
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {c : Fin r → ℂ}
    (hc : ∀ a, c a ≠ 0) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ)
    (h : (μsec ζ)ᴴ * Hb k * μsec ζ = Hb k) :
    ioG z z' (bigCell k r c (μsec ζ)) = io0 k r z z' μsec ζ := by
  set g := bigCell k r c (μsec ζ) with hgdef
  have hg : g ∈ B.GV k r := big_cell_mem_holds k r c _ hc h
  have hp : nu0' k r z z' μsec ζ = unitH k r (prW k r z' (wq k r z (μsec ζ))) := by
    unfold nu0'; rw [prWv_eq]; unfold NF.muZ; rw [embedded_inverse_mul_vec z c hc hz.1 h]
  have hpW : prW k r z' (wq k r z (μsec ζ)) ∈ Wsp k r z' := prW_mem hz' _

  have key : ∀ v : Fin (2 * r + k + 1) → ℂ,
      ioG z z' g *ᵥ v = NF.muZ k r μsec ζ *ᵥ
        (prW k r z' v - herm (Hpk k r) (prW k r z' v) (nu0' k r z z' μsec ζ) • nu0' k r z z' μsec ζ) := by
    intro v
    set u := prW k r z' v - herm (Hpk k r) (prW k r z' v) (nu0' k r z z' μsec ζ) • nu0' k r z z' μsec ζ with hu
    have huW : u ∈ Wsp k r z' := by
      refine Wsp_sub (prW_mem hz' v) (Wsp_smul _ ?_)
      rw [hp, unitH_eq]; exact Wsp_smul _ hpW
    have huwq : herm (Hpk k r) u (wq k r z (μsec ζ)) = 0 := by
      rw [← herm_prW_r huW, hu, hp]
      exact u_perp hz' hpW
    have hgu_wb : inWb k r (g *ᵥ u) := by
      rw [← Formalism.FourierDecayAlt.P.TwoByOneBlock.jV_wbPart huW.1, hgdef, Formalism.FourierDecayAlt.P.BigCellHermitian.bigCell_mulVec_jV]
      exact jV_inWb _
    have hguz : herm (Hpk k r) (g *ᵥ u) z = 0 := by
      rw [← gq_wq z c hz.1 h, ← hgdef, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hg, huwq]
    have hwv : wv k r z g u = 0 := by
      funext a
      show herm (Hpk k r) (g *ᵥ u) (fvec k r z a) = 0
      by_cases ha : a = Fin.last r
      · rw [ha, fv_last]; exact hguz
      · exact herm_wb_X (fv_X z a ha) (wb_hi hgu_wb)
    have hgam : gam k r z z' g u = 0 := by
      simp [gam, hwv]
    have hL : Lm k r z z' g *ᵥ u = u := by
      rw [Lm_mulVec, hgam]; simp
    unfold ioG
    rw [← mulVec_mulVec, PpG_gq hz.1 hz'.1 hc μsec ζ h, ← hu, Phi_mulVec, hL, prW_of_mem ⟨hgu_wb, hguz⟩,
      hgdef, gq_wb c _ huW.1]
    rfl
  ext i j
  have e1 : ioG z z' g i j = (ioG z z' g *ᵥ Pi.single j 1) i := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [e1, key]
  unfold io0
  rw [Matrix.of_apply, prWv_eq]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
