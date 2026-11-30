-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeUnique.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:18:24.4067+00:00
-- url     : https://prove2.me/submissions/ca347a96-5293-4cd5-9a56-26fdd3fae9df

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertDataEqOfLbIsoPowPull
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_a4.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUnique
import Theorems.hex_41.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_isTanAt_iff
import Theorems.hex_d4.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_hodgeInnerProduct_eq
import Theorems.hex_d7.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_hodgeInnerProduct_transfer
import Theorems.hex_8c.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_lift_eq
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_0a.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isTanAt_left
import Theorems.hex_d6.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isTanAt_right
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_ef.hex_94.Thm_GlobalTheory_Ex_UnifModel_iso_of_map
import Theorems.hex_59.hex_70.Thm_GlobalTheory_GenSpread_lbIso_pull_of_lbIso
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeUnique
open GlobalTheory.TangentOrigin ReciprocityTheory.ChartRestriction.G.TB.ValAt
namespace GlobalTheory.CompanionTheory.Ar.HodgeUnique
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S' S : Scheme.{0}) (t' : SAB H S') (t : SAB H S) (f : S' ⟶ S) (m : SABMap t' t f) (z : Sp ℂ ⟶ S') (v' w' : epsAt z ⟶ t'.G) (v w : epsAt (z ≫ f) ⟶ t.G), v'.left ≫ m.φ = v.left → w'.left ≫ m.φ = w.left → (∀ c, HodgeIP t'.G t'.PP.L z v' w' c ↔ HodgeIP t.G t.PP.L (z ≫ f) v w c) ∧ ∀ c c', HodgeIP t.G t.PP.L (z ≫ f) v w c → HodgeIP t.G t.PP.L (z ≫ f) v w c' → c = c' := by
  intro E _ _ _ H S' S t' t f m z v' w' v w ev ew
  refine ⟨fun c => ⟨fun h => ?_, fun h => ?_⟩, fun c c' h h' => hodgeInnerProduct_eq h h'⟩
  · refine hodgeInnerProduct_transfer t.PP.isLB ((isTanAt_iff m.cart ev).1 h.isTanAt_left) ((isTanAt_iff m.cart ew).1 h.isTanAt_right) h ?_
    intro A _ φ hp
    refine ⟨φ ≫ m.φ, hp.comp m.cart, GlobalTheory.GenSpread.lbIso_pull_of_lbIso (GlobalTheory.Ex.UnifModel.iso_of_map m) φ rfl, ?_, ?_⟩
    · intro x e
      rw [← Category.assoc, e, ev]
    · intro x e
      rw [← Category.assoc, e, ew]
  · refine hodgeInnerProduct_transfer t'.PP.isLB ((isTanAt_iff m.cart ev).2 h.isTanAt_left) ((isTanAt_iff m.cart ew).2 h.isTanAt_right) h ?_
    intro A _ a hp
    have hw' : a ≫ t.G.hom = (A.hom ≫ z) ≫ f := by rw [hp.1.w, Category.assoc]
    let φ := m.cart.1.lift a (A.hom ≫ z) hw'
    have h₁ : φ ≫ m.φ = a := m.cart.1.lift_fst _ _ _
    have h₂ : φ ≫ t'.G.hom = A.hom ≫ z := m.cart.1.lift_snd _ _ _
    refine ⟨φ, m.cart.cancel (by rw [h₁]; exact hp) h₂, ?_, ?_, ?_⟩
    · exact LBIso.symm (GlobalTheory.GenSpread.lbIso_pull_of_lbIso (GlobalTheory.Ex.UnifModel.iso_of_map m) φ h₁.symm)
    · intro x e
      exact lift_eq m.cart.1 h₁ h₂ e ev
    · intro x e
      exact lift_eq m.cart.1 h₁ h₂ e ew
end GlobalTheory.CompanionTheory.Ar.HodgeUnique
