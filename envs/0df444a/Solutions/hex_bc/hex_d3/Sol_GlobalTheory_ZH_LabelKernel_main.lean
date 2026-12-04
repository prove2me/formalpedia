-- Prove2me | solution 1 for GlobalTheory.ZH.LabelKernel.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:40:43.13247+00:00
-- url     : https://prove2.me/submissions/2816cf20-9464-43f7-a63b-fff5c41ea402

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
import Theorems.hex_eb.hex_3b.Thm_GlobalTheory_ZH_LabelKernel_exists_pair_of_integral
import Theorems.hex_4b.hex_fe.Thm_GlobalTheory_ZH_LabelKernel_exists_integral_of_pair
import Theorems.hex_85.hex_98.Thm_GlobalTheory_ZH_LabelKernel_pt_pow_eq_one
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_3e.hex_bd.Thm_GlobalTheory_IntegralTorsionImage_pow_eq_one_of_push
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_23.hex_48.Thm_GlobalTheory_ThetaBaseChange_pow_eq_one_of_push
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_TorusExt_equiv_qkShift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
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
namespace GlobalTheory.ZH.LabelKernel
theorem _root_.solution : Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (yy : S.Gam →+ u.D.toPre.X ⧸ (nsmulAddMonoidHom (S.r * S.N) : u.D.toPre.X →+ u.D.toPre.X).range), Function.Surjective yy → (∀ (a : S.Gam) (pk : QkPt u.D.toPre (PadicAlgCl p) (S.r * S.N)) (x : TFK (R := u.V) (PadicAlgCl p) ⟶ u.A.A), QkToAkU u.U.toUnifPre (PadicAlgCl p) (S.r * S.N) pk x → x.left ≫ u.φ = spMap y₀ ≫ (ρ.pt a).left → yy a = QuotientAddGroup.mk pk.y) → (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → ∀ a, a ∈ yy.ker ↔ u.Integral a := by
  intro hL hL₂ hT o Ω _ _ _ _ S ρ p _ y₀ u yy _ hyy _ a
  have : CharZero u.V := ((algebraMap (FractionRing u.V) (PadicAlgCl p)).comp (algebraMap u.V _)).charZero
  have hk : 1 ≤ S.r * S.N := Nat.mul_pos S.r_pos (lt_of_lt_of_le two_pos S.N_ge)
  have hR : AdmBase u.V (IsLocalRing.maximalIdeal u.V) := ⟨inferInstance, inferInstance, inferInstance, u.complete⟩
  have hI := (IsLocalRing.maximalIdeal.isMaximal u.V).ne_top
  obtain ⟨f, h₁, h₂, h₃, -⟩ := hT u.V u.complete u.A u.G u.D u.U (PadicAlgCl p) _ hk
  obtain ⟨xK, x₁, x₂⟩ : ∃ xK : Sp (FractionRing u.V) ⟶ u.A.A.left,
      xK ≫ u.φ = spMap u.yK ≫ (ρ.pt a).left ∧ xK ≫ u.A.A.hom = 𝟙 _ :=
    ⟨u.cart.1.lift (spMap u.yK ≫ (ρ.pt a).left) (𝟙 _) ((Category.assoc _ _ _).trans
      ((congrArg _ (Over.w (ρ.pt a))).trans ((Category.comp_id _).trans (Category.id_comp _).symm))),
      u.cart.1.lift_fst _ _ _, u.cart.1.lift_snd _ _ _⟩
  let x : TFK (R := u.V) (PadicAlgCl p) ⟶ u.A.A := Over.homMk (jFK (R := u.V) (PadicAlgCl p) ≫ xK)
    ((Category.assoc _ _ _).trans ((congrArg _ x₂).trans (Category.comp_id _)))
  have hx₁ : x.left ≫ u.φ = jFK (R := u.V) (PadicAlgCl p) ≫ spMap u.yK ≫ (ρ.pt a).left :=
    (Category.assoc _ _ _).trans (congrArg _ x₁)
  have hy : jFK (R := u.V) (PadicAlgCl p) ≫ spMap u.yK = spMap y₀ :=
    (Spec.map_comp _ _).symm.trans (congrArg spMap u.fac)
  have hx₂ : x.left ≫ u.φ = spMap y₀ ≫ (ρ.pt a).left :=
    hx₁.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ρ.pt a).left) hy))
  have hx : x ^ (S.r * S.N) = 1 := IntegralTorsionImage.pow_eq_one_of_push u.cart (ρ.pt a) x hx₁ (pt_pow_eq_one ρ a)
  have ih : u.U.gen.inv.left ≫ u.U.gen.hom.left = 𝟙 _ := congrArg Over.Hom.left u.U.gen.inv_hom_id
  have hi : u.U.gen.hom.left ≫ u.U.gen.inv.left = 𝟙 _ := congrArg Over.Hom.left u.U.gen.hom_inv_id
  constructor
  · intro ha
    obtain ⟨q, hq⟩ := h₂ x hx
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((hyy a q x ((h₁ _ _).2 hq.symm) hx₂).symm.trans ha)
    obtain ⟨X, hX⟩ := exists_integral_of_pair hR hI u.U hk hL hL₂ u.semi f h₁ h₃
      (TorusExt.qkShift u.D.tau_bimult q (-z)) (by
        show q.y + (S.r * S.N) • -z = 0
        rw [← hz, smul_neg]
        exact add_neg_cancel _) xK
      (congrArg (fun t => t.left) (((h₃ _ _).2 (TorusExt.equiv_qkShift u.D.tau_bimult q (-z))).symm.trans hq))
    refine ⟨X.left, xK ≫ u.U.gen.inv.left, Over.w X, (Category.assoc _ _ _).trans hX,
      (Category.assoc _ _ _).trans ((congrArg _ (Over.w u.U.gen.inv)).trans x₂), ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (xK ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u.φ) ih).trans (Category.id_comp _)))).trans x₁)
  · rintro ⟨h, w, w₁, w₂, w₃, w₄⟩
    have e : xK = w ≫ u.U.gen.hom.left := u.cart.1.hom_ext (x₁.trans (w₄.symm.trans (Category.assoc _ _ _).symm))
      (x₂.trans (w₃.symm.trans ((congrArg (w ≫ ·) (Over.w u.U.gen.hom).symm).trans (Category.assoc _ _ _).symm)))
    have e' : xK ≫ u.U.gen.inv.left ≫ pullback.fst u.G.hom (jK u.V) = jK u.V ≫ h :=
      (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ((congrArg (w ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hi).trans (Category.id_comp _)))).trans w₂))
    obtain ⟨q, hq, hqx⟩ := exists_pair_of_integral hR hI u.U hk hL (Over.homMk h w₁) x hx
      ((Category.assoc _ _ _).trans ((congrArg _ e').trans (Category.assoc _ _ _).symm))
    rw [AddMonoidHom.mem_ker, hyy a q x hqx hx₂, hq]
    rfl
end GlobalTheory.ZH.LabelKernel
