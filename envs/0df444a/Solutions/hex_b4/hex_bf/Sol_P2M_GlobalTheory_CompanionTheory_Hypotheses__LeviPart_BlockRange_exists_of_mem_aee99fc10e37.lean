-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_exists_of_mem_aee99fc10e37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:19.228043+00:00
-- url     : https://prove2.me/submissions/42a9735c-8bb0-4769-ba64-96902ee2dadb

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_be.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_form_4ae2d3696d93
import Theorems.hex_67.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_frameProj_eq_bc90d1b6d289
import Theorems.hex_6d.hex_cb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_blk_zero_7818a124effb
import Theorems.hex_02.hex_46.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_blk_one_f9498ab196a5
import Theorems.hex_9b.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_kills_dcc5b211ea4d
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4a.hex_a4.Thm_GlobalTheory_Mem_CovolTransport_cT_map
import Theorems.hex_cf.hex_a1.Thm_GlobalTheory_Mem_InfGroup_cT_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_UnitaryGlue_cT_map
import Theorems.hex_05.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_blockDiag_cancel_7ebe600023ff
import Theorems.hex_fb.hex_06.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_map_c1a6b63cea7b
import Theorems.hex_7d.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_perp_0bd920ffb326
import Theorems.hex_bc.hex_fe.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_frameProj_selfAdj_e0b22aa43529
import Theorems.hex_f4.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_xJ_frameProj_020f1d7b0a0f
import Theorems.hex_a3.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_yJ_frameProj_1fca84ee4e3d
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin r) E} {l d : ℕ}
variable (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
include hCM hJ hW
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
theorem _root_.solution {h : l + d ≤ r} {T : Finset (Fin r)} {k : Fin r} (hkT : k ∈ T) (hk : k.val + 1 = l + d)
    (hB : block T k = Set.range (bIdx h)) {m : GAd σ J} (hm : m ∈ glPart σ J X Y T k) :
    ∃ A : GL (Fin d) (AF F ⊗[F] E), (GlobalTheory.AdelicU.matHom (AF F) σ J m).1 =
      1 + adMat F (GlobalTheory.BlockForms.blkCols h X) * (A.1 - 1) * adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Y) * J) +
        adMat F (GlobalTheory.BlockForms.blkCols h Y) * (Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (A⁻¹).1 - 1) *
          adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h X) * J) := by
  obtain ⟨hlevi, hfix⟩ := Subgroup.mem_inf.1 hm
  have hst := Subgroup.mem_inf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hlevi k) hkT)
  obtain ⟨BX, -, eBX⟩ := hst.1
  obtain ⟨BY, -, eBY⟩ := hst.2
  have hgx : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (GlobalTheory.AdelicU.matHom (AF F) σ J m).1 * JR (F := F) (AF F) J * (GlobalTheory.AdelicU.matHom (AF F) σ J m).1 = JR (F := F) (AF F) J :=
    (show HR (AF F) σ J from m).2
  have hJR : JR (F := F) (AF F) J = J.map (inclR (F := F) (AF F)) := rfl
  have hJu : IsUnit (JR (F := F) (AF F) J).det := by
    rw [hJR, show (J.map (inclR (F := F) (E := E) (AF F))).det = inclR (F := F) (E := E) (AF F) J.det from
      (RingHom.map_det (inclR (F := F) (E := E) (AF F)) J).symm]
    exact (isUnit_iff_ne_zero.2 hJ.2).map (inclR (F := F) (E := E) (AF F))
  have hP' : (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) =
      adMat F (GlobalTheory.BlockForms.blkCols h X) * adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Y) * J) +
        adMat F (GlobalTheory.BlockForms.blkCols h Y) * adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h X) * J) := by
    rw [hB, frameProj_eq]
    refine (Matrix.map_add _ (map_add (inclR (F := F) (E := E) (AF F))) _ _).trans ?_
    exact congrArg₂ (· + ·) Matrix.map_mul Matrix.map_mul
  have hPs : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) ((frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F))) *
      JR (F := F) (AF F) J = JR (F := F) (AF F) J * (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) := by
    rw [Comm.cT_map, hJR, ← Matrix.map_mul, ← Matrix.map_mul, frameProj_selfAdj hCM hJ]
  have hQ : (GlobalTheory.AdelicU.matHom (AF F) σ J m).1 * (1 - (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F))) =
      1 - (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) := by
    have hQm : 1 - (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) =
        (1 - frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) := by
      rw [Matrix.map_sub _ (map_sub (inclR (F := F) (E := E) (AF F))), Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hQm]
    refine fix_of_perp hfix _ ?_ ?_
    · rw [Matrix.mul_sub, Matrix.mul_one, xJ_frameProj hW]
      exact blockDiag_cancel _
    · rw [Matrix.mul_sub, Matrix.mul_one, yJ_frameProj hCM hJ hW]
      exact blockDiag_cancel _
  rw [hP'] at hPs hQ
  have eX : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (adMat F (GlobalTheory.BlockForms.blkCols h X)) * JR (F := F) (AF F) J =
      adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h X) * J) := by
    rw [Comm.cT_map, hJR]
    exact (Matrix.map_mul).symm
  have eY : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (adMat F (GlobalTheory.BlockForms.blkCols h Y)) * JR (F := F) (AF F) J =
      adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Y) * J) := by
    rw [Comm.cT_map, hJR]
    exact (Matrix.map_mul).symm
  obtain ⟨f1, f2, f3⟩ := block_form hJu hgx eX eY (ad_blk_zero h hW.xx) (ad_blk_one h hW.xy)
    (ad_blk_one h (yx hCM hJ hW)) (ad_blk_zero h hW.yy) hPs hQ (block_kills h hk hW.xx eBX) (block_kills h hk hW.yy eBY)
  generalize adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Y) * J) *
    ((GlobalTheory.AdelicU.matHom (AF F) σ J m).1 * adMat F (GlobalTheory.BlockForms.blkCols h X)) = A at f1 f2 f3
  generalize adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h X) * J) *
    ((GlobalTheory.AdelicU.matHom (AF F) σ J m).1 * adMat F (GlobalTheory.BlockForms.blkCols h Y)) = A' at f1 f2 f3
  let Au : GL (Fin d) (AF F ⊗[F] E) := ⟨A, Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) A', mul_eq_one_comm.1 f3, f3⟩
  have i0 : A * (Au⁻¹).1 = 1 := Units.mul_inv Au
  have i1 : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (Au⁻¹).1 * Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) A = 1 := by
    rw [← Formalism.UG.cT_mul, i0, Formalism.UG.cT_one]
  have i2 : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (Au⁻¹).1 = A' := by
    calc Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (Au⁻¹).1
        = Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (Au⁻¹).1 * (Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) A * A') := by
          rw [f2, Matrix.mul_one]
      _ = A' := by rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
  exact ⟨Au, by rw [i2]; exact f1⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
