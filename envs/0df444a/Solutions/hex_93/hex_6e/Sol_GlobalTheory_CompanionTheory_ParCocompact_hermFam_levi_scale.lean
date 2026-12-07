-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParCocompact.hermFam_levi_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:01:50.676583+00:00
-- url     : https://prove2.me/submissions/3c39b762-dc22-4c04-ba2e-bdc50e9ed9f4

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_86.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalIdeleHermitianBound
import Theorems.hex_9a.hex_ea.Thm_GlobalTheory_CompanionTheory_ParCocompact_diag_rel
import Theorems.hex_da.hex_80.Thm_GlobalTheory_CompanionTheory_ParCocompact_line_conj
import Theorems.hex_49.hex_a0.Thm_GlobalTheory_CompanionTheory_ParCocompact_aniso_conj
import Theorems.hex_cf.hex_ba.Thm_GlobalTheory_CompanionTheory_ParCocompact_hR_of_conj
import Theorems.hex_7c.hex_1f.Thm_GlobalTheory_CompanionTheory_ParCocompact_JR_normMat
import Theorems.hex_f6.hex_f4.Thm_GlobalTheory_CompanionTheory_ParCocompact_adMat_anisoProj
import Theorems.hex_31.hex_3b.Thm_GlobalTheory_CompanionTheory_ParCocompact_JR_aniso
import Theorems.hex_bc.hex_92.Thm_GlobalTheory_CompanionTheory_ParCocompact_idele_norm
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_CompanionTheory_ParCocompact_idele_norm_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_47.hex_51.Thm_PositivityTheory_ThKR_unitaryA_matHom
import Theorems.hex_a2.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralBasisReduction_Bm_eq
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
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact
namespace GlobalTheory.CompanionTheory.ParCocompact
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ m ∈ leviMin σ J X Y, m ∈ minParOne σ J X → ∀ j, ∃ s : GroundTheory.Global.IdeleGroup F, 1 ≤ (GroundTheory.Global.IdeleGroup.ideleModule F s : ℝ) ∧ ∀ ξ : Fin n → E, hR (AF F) σ (hermFam σ J X Y j) ((matHom _ σ J m⁻¹).1 *ᵥ ratV F ξ) ((matHom _ σ J m⁻¹).1 *ᵥ ratV F ξ) = algebraMap (AF F) (AF F ⊗[F] E) (s : AF F) * inclR (F := F) (AF F) (hE σ (hermFam σ J X Y j) ξ ξ) := by
  intro F E _ _ _ _ _ σ h n J hJ r X Y hW m hm hm1 j
  obtain ⟨d, d', hX, hY⟩ := hm
  obtain ⟨B, hB, hXB, hu⟩ := hm1
  have hF := pfrA h hJ hW
  have hBd : diagonal d = B := (Bm_eq hF hX).symm.trans (Bm_eq hF hXB)
  have hU := unitaryA_matHom m
  have hUN := unitaryA_matHom m⁻¹
  have hMN : (matHom _ σ J m).1 * (matHom _ σ J m⁻¹).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hNM : (matHom _ σ J m⁻¹).1 * (matHom _ σ J m).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hunit : ∀ i, ∃ u : (AF F ⊗[F] E)ˣ, d i = u ∧ GlobalTheory.Doubling.absE F E u = 1 := fun i => by
    obtain ⟨u, e, e'⟩ := hu i
    exact ⟨u, by rw [← e, ← hBd, Matrix.diagonal_apply_eq], e'⟩
  rcases j with _ | i | i
  · refine ⟨1, ?_, fun ξ => ?_⟩
    · rw [map_one]
      exact le_refl _
    · rw [Units.val_one, map_one]
      refine hR_of_conj _ _ 1 ?_ ξ
      rw [one_smul, JR_aniso]
      exact aniso_conj hF hU hUN hMN hNM hX hY _ adMat_anisoProj
  · obtain ⟨u, e, hu1⟩ := hunit i
    obtain ⟨t, ht, et⟩ := idele_norm_inv h u hu1 (d' i) (by rw [← e]; exact diag_rel hF hU hX hY i)
    refine ⟨t, ht.ge, fun ξ => ?_⟩
    refine hR_of_conj _ _ _ ?_ ξ
    rw [et]
    change cT _ _ * JR (F := F) (AF F) (normMat σ (rowOf σ J Y i)) * _ = _ • JR (F := F) (AF F) (normMat σ (rowOf σ J Y i))
    rw [JR_normMat]
    exact line_conj hF.ss hU hMN hY i
  · obtain ⟨u, e, hu1⟩ := hunit i
    obtain ⟨t, ht, et⟩ := idele_norm h u hu1
    refine ⟨t, ht.ge, fun ξ => ?_⟩
    refine hR_of_conj _ _ _ ?_ ξ
    rw [et, ← e]
    change cT _ _ * JR (F := F) (AF F) (normMat σ (rowOf σ J X i)) * _ = _ • JR (F := F) (AF F) (normMat σ (rowOf σ J X i))
    rw [JR_normMat]
    exact line_conj hF.ss hU hMN hX i
end GlobalTheory.CompanionTheory.ParCocompact
