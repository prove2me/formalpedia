-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.VertForm.exists_vertical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:42.444921+00:00
-- url     : https://prove2.me/submissions/a24f627f-89ea-4c1e-b1e7-77b0ffb043f6

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_34.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalDivisorDegree
import Theorems.hex_e9.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_aeval_xpow
import Theorems.hex_a7.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_ym_ne_zero
import Theorems.hex_06.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_exists_frac
import Theorems.hex_95.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_zpow_ym
import Theorems.hex_77.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_unit_off
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_7c.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_exists_frac
import Theorems.hex_19.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_aeval_eq_zero_of_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_81.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_xpow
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.GeoModel
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.VertForm
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (p : ℕ) (Δ : Lat ξ Ω) (a : K → ℤ) (e₀ : Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → (∀ q : X, genPt ξ ⤳ q) → Δ.IsDegOn Set.univ y a e₀ → (∀ q, ¬ InFibre ξ p q → Δ q = Submodule.span (regAt ξ q) {1}) → ∃ f g : MRing J, IsVerticalDivisorAt (mCoordIdeal y) p (-a) f g ∧ MvPolynomial.aeval y g ≠ 0 ∧ MvPolynomial.aeval y f / MvPolynomial.aeval y g = e₀ := by
  intro X Ω _ ξ K _ J _ y p Δ a e₀ hT _ hDeg hΔ
  classical
  obtain ⟨c, hc⟩ := hT.cover (CptModel.self ξ)
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => Finset.prod_ne_zero_iff.1 hc.1 k (Finset.mem_univ k)
  obtain ⟨d, F, G, hF, hG, hG0, hFG⟩ :=
    GlobalTheory.CompanionTheory.Ar.VertForm.exists_frac (y := y) hT hc (e₀ * ∏ k, y ⟨k, c k⟩ ^ a k)
  have hZ := GlobalTheory.CompanionTheory.Ar.VertForm.zpow_ym hy a
  have hg0 : MvPolynomial.aeval y (G * ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.xpow c fun k => (a k).toNat) ≠ 0 := by
    rw [map_mul, GlobalTheory.CompanionTheory.Ar.VertForm.aeval_xpow]
    exact mul_ne_zero hG0 (GlobalTheory.CompanionTheory.Ar.VertForm.ym_ne_zero hy _)
  have hfg : MvPolynomial.aeval y (F * ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.xpow c fun k => (-a k).toNat) =
      e₀ * MvPolynomial.aeval y (G * ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.xpow c fun k => (a k).toNat) := by
    rw [map_mul, map_mul, GlobalTheory.CompanionTheory.Ar.VertForm.aeval_xpow, GlobalTheory.CompanionTheory.Ar.VertForm.aeval_xpow, hFG, ← hZ]
    ring
  have hb : ∀ k, (((d + fun k => (-a k).toNat) k : ℕ) : ℤ) - ((d + fun k => (a k).toNat) k : ℕ) = -a k := by
    intro k
    simp only [Pi.add_apply]
    omega
  have hFm := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul hF (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_xpow c fun k => (-a k).toNat)
  have hGm := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul hG (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_xpow c fun k => (a k).toNat)
  refine ⟨_, _, ⟨⟨_, _, hFm, hGm, funext hb⟩, fun h => ?_, fun h => ?_, fun W hW hP hrel hp => ?_⟩, hg0, ?_⟩
  · exact mul_ne_zero hDeg.1 hg0 (hfg ▸ SegreChart.aeval_eq_zero_of_mem y h)
  · exact hg0 (SegreChart.aeval_eq_zero_of_mem y h)
  · exact GlobalTheory.CompanionTheory.Ar.VertForm.unit_off hT hDeg hΔ hFm hGm hb hfg W hW hP hrel hp
  · rw [hfg, mul_div_cancel_right₀ _ hg0]
end GlobalTheory.CompanionTheory.Ar.VertForm
