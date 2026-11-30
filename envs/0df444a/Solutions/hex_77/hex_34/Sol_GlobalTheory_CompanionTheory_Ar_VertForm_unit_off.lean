-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.VertForm.unit_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:00:51.908194+00:00
-- url     : https://prove2.me/submissions/05aa2146-29ec-4cb3-9d64-193dae7367d4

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
import Theorems.hex_12.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_ym_add
import Theorems.hex_52.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_xpow_notMem
import Theorems.hex_3b.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_mh_sub
import Theorems.hex_0d.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_exists_rep
import Theorems.hex_46.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_IsRep_mem_of_mem
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_exists_prime
import Theorems.hex_6e.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_unitAt_mul
import Theorems.hex_95.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_VertForm_zpow_ym
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_30.hex_83.Thm_GlobalTheory_T_prime_chart_existsUnique_point
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization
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
import Theorems.hex_6c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_mem_mCoordIdeal_of_aeval_eq_zero_dc89286f7623
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_4c.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_C_zero_b41b49555e2b
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_97.hex_e2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_X__ddfde4c79f12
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.VertForm
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {y : (Σ k, J k) → Ω} {c : (k : K) → J k}
namespace GlobalTheory.CompanionTheory.Ar.VertForm
theorem _root_.solution {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : ℕ} {Δ : Lat ξ Ω} {a : K → ℤ} {e₀ : Ω}
    (hT : CoordTie ℤ ξ (segCo y)) (hDeg : Δ.IsDegOn Set.univ y a e₀)
    (hΔ : ∀ q, ¬ InFibre ξ p q → Δ q = Submodule.span (regAt ξ q) {1}) {f g : MRing J} {bf bg : K → ℕ}
    (hf : IsMultiHomog f bf) (hg : IsMultiHomog g bg) (hb : ∀ k, (bf k : ℤ) - bg k = - a k)
    (hfg : MvPolynomial.aeval y f = e₀ * MvPolynomial.aeval y g) (W : Ideal (MRing J)) (hW : W.IsPrime)
    (hP : mCoordIdeal y ≤ W) (hrel : IsRelevant W) (hp : (MvPolynomial.C (p : ℤ) : MRing J) ∉ W) :
    ∃ u v : MRing J, u ∉ W ∧ v ∉ W ∧ u * f - v * g ∈ mCoordIdeal y := by
  choose c hc using hrel
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h0 => hc k (hP (mem_mCoordIdeal_of_aeval_eq_zero y
    (isMultiHomog_X' k (c k)) (by simpa using h0)))
  have hsc : segCo y c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hy k
  obtain ⟨I, hI, hmem⟩ := exists_prime hsc hP hc
  obtain ⟨q, ⟨hq, hu⟩, -⟩ := GlobalTheory.T.prime_chart_existsUnique_point X Ω ξ ℤ _ (segCo y) hT c hsc I hI
  have hpI : (p : chartA y c) ∉ I := fun h => by
    obtain ⟨d, G, hr, hG⟩ := (hmem _).1 h
    have h2 : IsRep y c (((p : chartA y c)) : Ω) 0 (MvPolynomial.C (p : ℤ)) :=
      ⟨isMultiHomog_C_zero _, by simp [ym]⟩
    exact hp (hr.mem_of_mem hP hc h2 hG)
  have hpu : unitAt ξ q (p : Ω) := by simpa using (hu _).1 hpI
  have hΔ1 := hΔ q (fun hf' => hf' hpu)
  have hΔ2 := hDeg.2 q trivial c hq
  obtain ⟨s, hs⟩ : ∃ s, s = (∏ k, y ⟨k, c k⟩ ^ a k) * e₀ := ⟨_, rfl⟩
  rw [smul_eq_mul, ← hs] at hΔ2
  have hs1 : s ∈ Submodule.span (regAt ξ q) {(1 : Ω)} := by
    rw [← hΔ1, hΔ2]; exact Submodule.mem_span_singleton_self _
  have h1s : (1 : Ω) ∈ Submodule.span (regAt ξ q) {s} := by
    rw [← hΔ2, hΔ1]; exact Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hs1
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 h1s
  have hr2 : (r : Ω) = s := by simpa [Subring.smul_def] using hr
  have hr3 : (r' : Ω) * s = 1 := by simpa [Subring.smul_def] using hr'
  have hsu : unitAt ξ q s := ⟨right_ne_zero_of_mul_eq_one hr3, hr2 ▸ r.2, by
    rw [← eq_inv_of_mul_eq_one_left hr3]; exact r'.2⟩
  obtain ⟨t, ht, hut, hts⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ _ (segCo y) hT c q hq s).1 hsu.2.1
  have hv : (⟨t, ht⟩ : chartA y c) ∉ I := (hu _).2 hut
  have hu' : (⟨t * s, hts⟩ : chartA y c) ∉ I := (hu _).2 (unitAt_mul hut hsu)
  obtain ⟨dv, V, hV⟩ := exists_rep hsc ht
  obtain ⟨du, U, hU⟩ := exists_rep hsc hts
  have hVW : V ∉ W := fun h => hv ((hmem _).2 ⟨dv, V, hV, h⟩)
  have hUW : U ∉ W := fun h => hu' ((hmem _).2 ⟨du, U, hU, h⟩)
  have hZ := zpow_ym hy a
  refine ⟨V * xpow c (du + fun k => (a k).toNat), U * xpow c (dv + fun k => (-a k).toNat),
    fun h => (hW.mem_or_mem h).elim hVW (xpow_notMem hc _),
    fun h => (hW.mem_or_mem h).elim hUW (xpow_notMem hc _), ?_⟩
  refine mem_mCoordIdeal_of_aeval_eq_zero y (d := dv + (du + fun k => (a k).toNat) + bf)
    (mh_sub (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul hV.1 (isMultiHomog_xpow _ _)) hf) ?_) ?_
  · have e : dv + (du + fun k => (a k).toNat) + bf = du + (dv + fun k => (-a k).toNat) + bg := by
      funext k
      have := hb k
      simp only [Pi.add_apply]
      omega
    rw [e]
    exact ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.isMultiHomog_mul hU.1 (isMultiHomog_xpow _ _)) hg
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, aeval_xpow, aeval_xpow, hV.2, hU.2, hfg, ym_add, ym_add,
      ← hZ, hs]
    ring
end GlobalTheory.CompanionTheory.Ar.VertForm
