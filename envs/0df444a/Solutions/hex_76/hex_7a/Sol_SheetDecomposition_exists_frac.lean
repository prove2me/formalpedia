-- Prove2me | solution 1 for SheetDecomposition.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:50.917135+00:00
-- url     : https://prove2.me/submissions/888459cd-9125-43bf-b44a-50e49549e5fe

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Theorems.hex_5d.hex_7c.Thm_SheetDecomposition_evalPt_top
import Theorems.hex_32.hex_40.Thm_SheetDecomposition_mem_basicOpen_iff
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.TangentOrigin
namespace SheetDecomposition
theorem _root_.solution {Z : Scheme.{0}} {R : Type} [CommRing R] (v : Sp R ⟶ Z) (U : Z.Opens) (f : Γ(Z, U))
    (φ₀ : R →+* DualNumber ℂ) (h₀ : ⊤ ≤ (spMap φ₀ ≫ v) ⁻¹ᵁ U) :
    ∃ (a r : R) (k : ℕ), (φ₀ r).fst ≠ 0 ∧ ∀ φ : R →+* DualNumber ℂ, (φ r).fst ≠ 0 →
      ∃ h : ⊤ ≤ (spMap φ ≫ v) ⁻¹ᵁ U, evalPt (spMap φ ≫ v) U h f * φ r ^ k = φ a := by
  let p₀ : Sp R := (spMap fstC ≫ spMap φ₀) (default : PrimeSpectrum ℂ)
  have hmem : p₀ ∈ v ⁻¹ᵁ U := by
    have h1 : ⊤ ≤ spMap φ₀ ⁻¹ᵁ (v ⁻¹ᵁ U) := by rwa [Scheme.Hom.comp_preimage] at h₀
    exact (GlobalTheory.top_le_preimage_iff_mem _ _).1 ((top_le_preimage_iff _ _).1 h1)
  obtain ⟨r, hrU, hr0⟩ := (isAffineOpen_top (Sp R)).exists_basicOpen_le (V := v ⁻¹ᵁ U) ⟨p₀, hmem⟩ trivial
  obtain ⟨⟨hh, s⟩, hk⟩ := IsLocalization.surj (Submonoid.powers r) ((v.appLE U _ hrU).hom f)
  obtain ⟨k, hks⟩ := s.2
  dsimp only at hk hks
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom hh, (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom r, k, ?_,
    fun φ hφ => ?_⟩
  · rw [← mem_basicOpen_iff, top_le_preimage_iff]
    exact (GlobalTheory.top_le_preimage_iff_mem _ _).2 hr0
  · have hD := (mem_basicOpen_iff φ r).2 hφ
    have hU : ⊤ ≤ (spMap φ ≫ v) ⁻¹ᵁ U := by
      rw [Scheme.Hom.comp_preimage]
      exact hD.trans (Scheme.Hom.preimage_mono _ hrU)
    refine ⟨hU, ?_⟩
    have e := congrArg (evalPt (spMap φ) _ hD) hk
    have e2 : ∀ x : Γ(Sp R, ⊤), evalPt (spMap φ) _ hD (algebraMap Γ(Sp R, ⊤) Γ(Sp R, (Sp R).basicOpen r) x) =
        φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x) := fun x =>
      (evalPt_res (spMap φ) le_top le_rfl hD x).trans (evalPt_top φ x)
    rw [map_mul, e2, e2, ← hks, map_pow, map_pow] at e
    rw [← e]
    congr 1
end SheetDecomposition
