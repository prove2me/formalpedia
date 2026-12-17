-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolSpread.exists_noeth_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:26.489052+00:00
-- url     : https://prove2.me/submissions/ce992384-1186-437f-ba55-894dc1ada9c9

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianScheme
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_b4.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeSpreadsOutStatement
import Definitions.hex_52.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeModelBaseChangeSubalgebra
import Definitions.hex_05.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_LineBundleSpreadsOut
import Definitions.hex_2c.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsNoethModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ad.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Approx_isAbelianScheme_of_isGrpPullback
import Theorems.hex_86.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Approx_lb_descends_fg
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Approx_model_passes_to_subalgebra
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_fa.hex_b6.Thm_GlobalTheory_T_abelian_scheme_spreads_out
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolSpread
namespace GlobalTheory.CompanionTheory.PolSpread
theorem _root_.solution (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) (L : LB A.left) (hL : L.IsLB) :
    ∃ (S : Type) (_ : CommRing S) (σ : S →+* R) (B : Over (Sp S)) (_ : GrpObj B) (φ : A.left ⟶ B.left)
      (M : LB B.left), IsNoetherianRing S ∧ IsAbelianScheme B ∧ SmoothOfRelativeDimension g B.hom ∧
      IsGrpPullback A B (spMap σ) φ ∧ M.IsLB ∧ LBIso L (M.pull φ) := by
  obtain ⟨S₀, B₀, _, φ₀, -, hft, hB₀, hg₀, hp₀⟩ := GlobalTheory.T.abelian_scheme_spreads_out R g A ∅ hA hg
  have : IsNoetherianRing S₀ := Algebra.FiniteType.isNoetherianRing ℤ S₀
  have := hB₀.proper
  have hp₀' : IsGrpPullback A B₀ (spMap (algebraMap S₀ R)) φ₀ := hp₀
  obtain ⟨C, hC, M, hM, hiso⟩ := GlobalTheory.CompanionTheory.Ar.Approx.lb_descends_fg S₀ R B₀.left A.left B₀.hom A.hom φ₀
    inferInstance inferInstance hp₀'.1 L hL
  obtain ⟨inst, φ₁, h₁, h₂, h₃⟩ := GlobalTheory.CompanionTheory.Ar.Approx.model_passes_to_subalgebra S₀ R A B₀ φ₀ hp₀' C
  have hCn : IsNoetherianRing C :=
    have := (Subalgebra.fg_iff_finiteType C).1 hC
    Algebra.FiniteType.isNoetherianRing S₀ C
  exact ⟨C, inferInstance, C.val.toRingHom, _, inst, φ₁, M, hCn,
    GlobalTheory.PolPull.isAbelianScheme_of_isGrpPullback hB₀ h₁,
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback B₀.hom _) hg₀,
    h₂, hM, hiso φ₁ h₃ h₂.1.w⟩
end GlobalTheory.CompanionTheory.PolSpread
