-- Prove2me | solution 1 for GlobalTheory.ArcPointDescent.point_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:30:08.373095+00:00
-- url     : https://prove2.me/submissions/796a82cc-2f51-42b2-b4a2-868893f2d2f7

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Theorems.hex_29.hex_84.Thm_GlobalTheory_ArcPointDescent_exists_common
import Theorems.hex_55.hex_0b.Thm_GlobalTheory_ArcPointDescent_admissibleBase_maximalIdeal_completeDVR
import Theorems.hex_5e.hex_91.Thm_GlobalTheory_ArcPointDescent_epi_spMap
import Theorems.hex_d4.hex_aa.Thm_GlobalTheory_ArcPointDescent_sp_comp
import Theorems.hex_34.hex_43.Thm_GlobalTheory_ArcPointDescent_exists_frac
import Theorems.hex_d3.hex_b0.Thm_GlobalTheory_ArcPointDescent_frac_ext
import Theorems.hex_06.hex_f1.Thm_GlobalTheory_ArcPointDescent_mono_j
import Theorems.hex_96.hex_b2.Thm_GlobalTheory_ArcPointDescent_hasArcData_pull
import Theorems.hex_5c.hex_80.Thm_GlobalTheory_ArcPointDescent_exists_data
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_T_model_points_eq_of_same_degeneration_data
import Theorems.hex_c8.hex_43.Thm_GlobalTheory_ThetaDescent_epi_spMap
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l}
variable {O' : Type} [CommRing O'] [IsDomain O'] {R₁ : Type} [CommRing R₁] [IsDomain R₁] {g : PowerSeries O' →+* R₁}
  {y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c}
variable {W₀ : ValuationSubring ℂ} {Y : Model Xo c (c.V W₀).subtype} {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
namespace GlobalTheory.ArcPointDescent
theorem _root_.solution (h1 : Laws) (h2 : Laws2) (h3 : Laws3) (h4 : Laws4) (h5 : Laws5) [CharZero O'] (hg : g.Finite)
    (h : TraitData Y a g y₁) {V F : Type} [CommRing V] [IsDomain V] [IsLocalRing V]
    (hV : CDvr V) [Field F] [IsAlgClosed F] [Algebra V F] [FaithfulSMul V F] [Algebra.IsAlgebraic V F]
    (φ : PowerSeries O' →+* V) (φi : Function.Injective φ) (hu : ¬ IsUnit (φ PowerSeries.X)) (ka₁ ka₂ : FractionRing R₁ →+* F)
    (hka₁ : ∀ r, ka₁ (algebraMap R₁ _ (g r)) = algebraMap V F (φ r))
    (hka₂ : ∀ r, ka₂ (algebraMap R₁ _ (g r)) = algebraMap V F (φ r)) : spMap ka₁ ≫ y₁ = spMap ka₂ ≫ y₁ := by
  have Fi := FaithfulSMul.algebraMap_injective V F
  obtain ⟨A₁, _, _, _, α₁, ψ₁, ρ₁, χ₁, hA₁, f₁, i₁, a₁, r₁, s₁, p₁, d₁⟩ := exists_data hg h hV φ hu ka₁ hka₁
  obtain ⟨A₂, _, _, _, α₂, ψ₂, ρ₂, χ₂, hA₂, f₂, i₂, a₂, r₂, s₂, p₂, d₂⟩ := exists_data hg h hV φ hu ka₂ hka₂
  obtain ⟨W, _, _, _, α, ω, e₁, e₂, hW, αf, ωi, hα, he₁, he₂⟩ := exists_common hV α₁ f₁ (RingHom.id V) ψ₁ a₁
    α₂ f₂ (RingHom.id V) ψ₂ a₂
  obtain ⟨ωK, hωK⟩ := exists_frac ω ωi
  have αi : Function.Injective α := fun x x' e => Fi (by rw [← hα, ← hα, e])
  have key : ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (α' : V →+* A) (ψ : A →+* F) (ρ : R₁ →+* A)
      (χ : Sp A ⟶ Y.X) (ka : FractionRing R₁ →+* F) (e : A →+* W), CDvr A → Function.Injective ψ →
      (∀ v, ψ (α' v) = algebraMap V F v) → (∀ r, ψ (ρ r) = ka (algebraMap R₁ _ r)) →
      χ ≫ Y.s = spMap (α'.comp (φ.comp PowerSeries.C)) ≫ spMap b → spMap ψ ≫ χ = spMap ka ≫ y₁ ≫ Y.j →
      Y.HasArcData a (IsLocalRing.maximalIdeal A) (α'.comp (φ.comp PowerSeries.C)) (α' (φ PowerSeries.X)) χ →
      (∀ x, ω (e x) = ψ x) → ∃ (χ' : Sp W ⟶ Y.X) (y : Sp (FractionRing W) ⟶ Xo.XF c), y ≫ Y.j = jK W ≫ χ' ∧
        χ' ≫ Y.s = spMap (α.comp (φ.comp PowerSeries.C)) ≫ spMap b ∧ spMap ω ≫ χ' = spMap ka ≫ y₁ ≫ Y.j ∧
        Y.HasArcData a (IsLocalRing.maximalIdeal W) (α.comp (φ.comp PowerSeries.C)) (α (φ PowerSeries.X)) χ' := by
    intro A _ _ _ α' ψ ρ χ ka e hA i a' r s p d he
    have ei : Function.Injective e := fun x x' q => i (by rw [← he, ← he, q])
    have hc : ∀ v, e (α' v) = α v := fun v => ωi (by rw [he, a', hα])
    have hc' : e.comp α' = α := RingHom.ext hc
    have el : IsLocalHom e := (RingHom.Finite.of_comp_finite (f := α') (hc' ▸ αf)).to_isIntegral.isLocalHom ei
    have ρi : Function.Injective ρ := fun x x' q => IsFractionRing.injective R₁ (FractionRing R₁)
      (ka.injective (by rw [← r, ← r, q]))
    obtain ⟨gW, hgW⟩ := exists_frac ((algebraMap W (FractionRing W)).comp (e.comp ρ))
      ((IsFractionRing.injective W _).comp (ei.comp ρi))
    have q : ωK.comp gW = ka := frac_ext fun x => by
      rw [RingHom.comp_apply, hgW, RingHom.comp_apply, hωK, RingHom.comp_apply, he, r]
    have p' : spMap ω ≫ spMap e ≫ χ = spMap ka ≫ y₁ ≫ Y.j := by rw [← Category.assoc, sp_comp he, p]
    have d' := hasArcData_pull h1 h3 h4 h5 hA hW e ei el d
    rw [← RingHom.comp_assoc, hc', hc] at d'
    refine ⟨spMap e ≫ χ, spMap gW ≫ y₁, ?_, ?_, p', d'⟩
    · have := epi_spMap ωK
      rw [← cancel_epi (spMap ωK), ← Category.assoc _ (jK W), sp_comp hωK, p', ← q, spMap_comp]
      simp only [Category.assoc]
    · rw [Category.assoc, s, ← Category.assoc, ← spMap_comp, ← RingHom.comp_assoc, hc']
  obtain ⟨χ, y, j, s, p, d⟩ := key A₁ α₁ ψ₁ ρ₁ χ₁ ka₁ e₁ hA₁ i₁ a₁ r₁ s₁ p₁ d₁ he₁
  obtain ⟨χ', y', j', s', p', d'⟩ := key A₂ α₂ ψ₂ ρ₂ χ₂ ka₂ e₂ hA₂ i₂ a₂ r₂ s₂ p₂ d₂ he₂
  have := hW.2.2
  have eq : χ = χ' := GlobalTheory.T.model_points_eq_of_same_degeneration_data h1 h2 h3 h4 h5 E H D l Xo c W₀ Y O' b a W _ _ _ (admissibleBase_maximalIdeal_completeDVR hW)
    (IsLocalRing.maximalIdeal.isMaximal W).ne_top (αi.comp (φi.comp PowerSeries.C_injective)) χ χ' y y' j j' s s' d d'
  have := mono_j Y
  rw [← cancel_mono Y.j, Category.assoc, Category.assoc, ← p, ← p', eq]
end GlobalTheory.ArcPointDescent
