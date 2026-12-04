-- Prove2me | solution 1 for GlobalTheory.CMExistsCompare.exists_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:01.464982+00:00
-- url     : https://prove2.me/submissions/b54cac91-6c27-4ab5-b04c-8b69096c7bce

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TensorObjectExistence
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_4a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmDatumFormSqrtNegDPurePeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsTenBaseChange
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_cb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmExistsOnOfPointCarriesObject
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_CMExistsCompare_int_eq_of_exp
import Theorems.hex_e2.hex_46.Thm_GlobalTheory_CMExistsCompare_linear_eq_zero_of_countable
import Theorems.hex_3d.hex_ca.Thm_GlobalTheory_CMExistsCompare_countable_la
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ca.hex_0d.Thm_GlobalTheory_Moduli_LevelAction_map_zero_of_add
import Theorems.hex_87.hex_8f.Thm_GlobalTheory_UnifPoint_IsExp_exists_linearEquiv
import Theorems.hex_a1.hex_1e.Thm_GlobalTheory_UnifPoint_eq_iff_sub_of_add
import Theorems.hex_56.hex_ff.Thm_GlobalTheory_UnifPoint_map_zero_of_add
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke.TensorObjectExistence
noncomputable section
open GlobalTheory GlobalTheory.CMExistsCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D₁ D₂ : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {P₁ : D₁.La →+ (Fin g → ℂ)} {P₂ : D₂.La →+ (Fin g → ℂ)}
namespace GlobalTheory.CMExistsCompare
theorem _root_.solution {S : Scheme.{0}} {t : SAB H S} {x : Sp ℂ ⟶ S} {e₁ e₂ : (Fin g → ℂ) → (Over.mk x ⟶ t.G)}
    (h₁ : IsExpAt t x D₁ ty P₁ e₁) (h₂ : IsExpAt t x D₂ ty P₂ e₂) (hd : UnifPoint.IsExp e₂) :
    ∃ (ψ : D₁.La →ₗ[𝓞 E] D₂.La) (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)), Function.Surjective ψ ∧
      (∀ a b, D₂.EF (ψ a) (ψ b) = D₁.EF a b) ∧ (∀ a, P₂ (ψ a) = h (P₁ a)) ∧ (∀ z, e₂ (h z) = e₁ z) ∧
      ∀ (a : 𝓞 E) z, h (fun k => ty k (a : E) * z k) = fun k => ty k (a : E) * h z k := by
  obtain ⟨hP₁, hol₁, add₁, on₁, ker₁, lin₁, w₁⟩ := h₁
  obtain ⟨hP₂, hol₂, add₂, on₂, ker₂, lin₂, w₂⟩ := h₂
  have := t.semi.separated
  have c₁ := countable_la D₁
  have c₂ := countable_la D₂
  let Λ : Submodule ℤ (Fin g → ℂ) := AddSubgroup.toIntSubmodule P₂.range
  have : DiscreteTopology Λ := hP₂.2.2.1
  have : IsZLattice ℝ Λ := ⟨hP₂.2.2.2.1⟩
  obtain ⟨h, hh⟩ := hd.exists_linearEquiv Λ ker₂ add₁ on₁ hol₁
    ((Set.countable_range P₁).mono fun z hz => (ker₁ z).1 hz)
  have hc : ∀ (a : 𝓞 E) z, h (fun k => ty k (a : E) * z k) = fun k => ty k (a : E) * h z k := fun a z => by
    let d : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := LinearMap.pi fun k => ty k (a : E) • LinearMap.proj k
    refine sub_eq_zero.1 (linear_eq_zero_of_countable (h.toLinearMap ∘ₗ d - d ∘ₗ h.toLinearMap)
      (Set.countable_range P₂) (fun v => (ker₂ _).1 ((UnifPoint.eq_iff_sub_of_add add₂ _ _).1 ?_)) z)
    exact (hh _).trans ((lin₁ a v).trans (((lin₂ a (h v)).trans (by rw [hh])).symm))
  have hz₁ := UnifPoint.map_zero_of_add add₁
  choose ψ hψ using fun a => (ker₂ (h (P₁ a))).1 ((hh _).trans ((ker₁ _).2 ⟨a, rfl⟩))
  refine ⟨⟨⟨ψ, fun a b => hP₂.2.1 (by rw [map_add, hψ, hψ, hψ, map_add, map_add])⟩, fun s a => hP₂.2.1 ?_⟩, h,
    fun b => ?_, fun a b => ?_, hψ, hh, hc⟩
  · rw [hψ, show P₁ (s • a) = _ from funext (hP₁.1 s a), hc]
    funext k
    rw [RingHom.id_apply, hP₂.1, hψ]
  · obtain ⟨a, ha⟩ := (ker₁ (h.symm (P₂ b))).1 (by rw [← hh, h.apply_symm_apply]; exact (ker₂ _).2 ⟨b, rfl⟩)
    exact ⟨a, hP₂.2.1 ((hψ a).trans (by rw [ha, h.apply_symm_apply]))⟩
  · refine int_eq_of_exp fun k hk => ?_
    have u₁ := w₁ k a b (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    have u₂ := w₂ k (ψ a) (ψ b) (Units.mk0 _ (Complex.exp_ne_zero _)) hk rfl
    rw [hψ, hψ, ← map_smul h, ← map_smul h, hh, hh] at u₂
    exact congrArg Units.val (weilIs_unique_fieldPoint _ _ _ t.PP.isLB ℂ x k _ _ _ _ u₂ u₁)
end GlobalTheory.CMExistsCompare
