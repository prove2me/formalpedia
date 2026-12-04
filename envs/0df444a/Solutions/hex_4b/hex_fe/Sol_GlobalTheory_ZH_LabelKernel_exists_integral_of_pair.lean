-- Prove2me | solution 1 for GlobalTheory.ZH.LabelKernel.exists_integral_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:34.682026+00:00
-- url     : https://prove2.me/submissions/d5f928c2-bdb2-42fd-aaf9-4a2c836e1e87

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FurtherLawsOfLaws
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_79.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LabelMapKernelEqIntegralTorsion
import Theorems.hex_0e.hex_25.Thm_GlobalTheory_ZH_LabelKernel_spMap_jFK
import Theorems.hex_1e.hex_3f.Thm_GlobalTheory_ZH_LabelKernel_exists_integral_of_fixed
import Theorems.hex_7b.hex_6c.Thm_GlobalTheory_ZH_LabelKernel_exists_level
import Theorems.hex_f8.hex_5a.Thm_GlobalTheory_ZH_LabelKernel_pow_eq_one_of_chain
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_34.Thm_GlobalTheory_FixedPoint_point_ext
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_f8.hex_16.Thm_GlobalTheory_FormalPoint_existsUnique_isPointOf_unit
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_b3.hex_36.Thm_GlobalTheory_T_qkToAkU_iff_galois_equivariant
import Theorems.hex_32.hex_dd.Thm_GlobalTheory_TorusExt_eq_gtExt_iff
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_59.hex_c5.Thm_GlobalTheory_TorusExt_isZero_iff_eq
import Theorems.hex_24.hex_94.Thm_GlobalTheory_TorusExt_qkExt_iff
import Theorems.hex_15.hex_af.Thm_GlobalTheory_TorusToProper_point_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_23.hex_43.Thm_GlobalTheory_furtherLaws_of_laws
import Theorems.hex_ac.hex_e0.Thm_GlobalTheory_qkToAkU_of_integral_torsion
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LabelKernel
open GlobalTheory.TorsionIntegral
open GlobalTheory.FormalPoint GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]
variable (hR : AdmBase V I) (hI : I ≠ ⊤) (U : Unif I D A G) {F : Type} [Field F] [Algebra (FractionRing V) F]
  {k : ℕ} (hk : 1 ≤ k)
include hR hI hk
attribute [local instance] gtGroup
namespace GlobalTheory.ZH.LabelKernel
theorem _root_.solution [ValuationRing V] [CharZero V] [IsAlgClosed F] (hL : Laws) (hL₂ : Laws2)
    (hG : IsSemiAbelian G) (f : QkPt D.toPre F k → (TFK (R := V) F ⟶ A.A))
    (h₁ : ∀ p x, QkToAkU U.toUnifPre F k p x ↔ x = f p) (h₂ : ∀ p p', f p = f p' ↔ QkPt.Equiv D.toPre F p p')
    (p : QkPt D.toPre F k) (hp : p.y = 0) (xK : Sp (FractionRing V) ⟶ A.A.left)
    (hx : (f p).left = jFK (R := V) F ≫ xK) :
    ∃ X : 𝟙_ (Over (Sp V)) ⟶ G, xK ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK V) = jK V ≫ X.left := by
  have := hR.2.2.2
  obtain ⟨l₃, l₄, l₅, -⟩ := furtherLaws_of_laws hL twistBaseChange
  have hB := D.tau_bimult
  have fix : ∀ σ : F ≃ₐ[FractionRing V] F, p.g.b.left = spMap (σ : F →+* F) ≫ p.g.b.left ∧ ∀ χ,
      LB.Gen.Corr D.toPre.P.L _ _ _ _ (p.g.s χ) (LB.pullGen D.toPre.P.L _ _ (p.g.s χ) (spMap (σ : F →+* F))) := by
    intro σ
    have hσ : (σ : F →+* F).comp (algebraMap (FractionRing V) F) = algebraMap (FractionRing V) F :=
      RingHom.ext σ.commutes
    have e := (T.qkToAkU_iff_galois_equivariant ⟨hL, hL₂, l₃, l₄, l₅⟩ V I hR D A G hG U F F σ.toAlgHom k hk p (qkExt hB _ hσ p) (f p) (f p)
      ((qkExt_iff hB _ hσ _ _).2 rfl) (hx.trans ((congrArg (· ≫ xK) (spMap_jFK σ).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (spMap (σ : F →+* F) ≫ ·) hx.symm))))).1 ((h₁ _ _).2 rfl)
    obtain ⟨z, hz, hg⟩ := (equiv_iff hB _ _).1 ((h₂ _ _).1 ((h₁ _ _).1 e))
    have hz' : (k : ℤ) • z = 0 := by
      rw [natCast_zsmul]
      exact left_eq_add.1 (show p.y = p.y + k • z from hz)
    obtain rfl : z = 0 := (smul_eq_zero.1 hz').resolve_left (by omega)
    rw [map_zero, add_zero] at hg
    exact (eq_gtExt_iff _ hσ _ _).1 hg.symm
  obtain ⟨gp, hgp, h, hh, h₀⟩ := exists_integral_of_fixed hk p.g
    ⟨k • p.g, (isNsmul_iff_eq _ _ _).2 rfl, (isZero_iff_eq _).2 (by rw [qk_nsmul hB, hp, map_zero])⟩
    (fun σ => (fix σ).1) fun σ => (fix σ).2
  obtain ⟨X, hX, -⟩ := existsUnique_isPointOf_unit U.toUnifPre gp
  let y : TFK (R := V) F ⟶ (Over.pullback (jK V)).obj G :=
    Over.homMk (pullback.lift (toUnit (TF (R := V) F) ≫ X).left (jFK (R := V) F)
      (Over.w (toUnit (TF (R := V) F) ≫ X))) (pullback.lift_snd _ _ _)
  have hy : (y ≫ U.gen.hom).left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK V) =
      (toUnit (TF (R := V) F) ≫ X).left := by
    rw [← Category.assoc, ← Over.comp_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact pullback.lift_fst _ _ _
  have e := (h₁ _ _).1 (qkToAkU_of_integral_torsion hL V I hR hI D A G U k hk X gp
    (pow_eq_one_of_chain hL.globalFns hX hh h₀) (exists_level hX) F p _ hp hgp hy)
  rw [e, hx] at hy
  exact ⟨X, FixedPoint.point_ext (K₁ := F) ((Category.assoc _ _ _).symm.trans (hy.trans (Category.assoc _ _ _)))⟩
end GlobalTheory.ZH.LabelKernel
