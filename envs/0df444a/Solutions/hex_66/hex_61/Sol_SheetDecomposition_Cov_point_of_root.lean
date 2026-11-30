-- Prove2me | solution 1 for SheetDecomposition.Cov.point_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:54:42.494306+00:00
-- url     : https://prove2.me/submissions/7c864fbc-f48a-443a-95f6-a9aaa60d3ecb

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Theorems.hex_7e.hex_b5.Thm_SheetDecomposition_Cov_val_pull
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_05.hex_cb.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_res
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_b4.hex_17.Thm_P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_1a.Thm_SheetDecomposition_CovSch_eq_of_val
import Theorems.hex_e1.hex_cc.Thm_SheetDecomposition_CovSch_exists_frac
import Theorems.hex_b5.hex_85.Thm_SheetDecomposition_CovSch_exists_of_hom
import Theorems.hex_76.hex_41.Thm_SheetDecomposition_CovSch_val_comp
import Theorems.hex_96.hex_51.Thm_SheetDecomposition_CovSch_val_res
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
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar CovSch CovAlg
open SheetDecomposition.Cov
variable {X Y : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {ξ : Sp Ω ⟶ X} {ξ₀ : Sp Ω₀ ⟶ Y} {f : X ⟶ Y}
  {fn : Ω₀ →+* Ω}
namespace SheetDecomposition.Cov
theorem _root_.solution (hξ : IsCptGen ξ) (hall : ∀ q : X, genPt ξ ⤳ q) (hdom : ξ ≫ f = spMap fn ≫ ξ₀)
    {U U₀ : Y.Opens} (hU₀ : IsAffineOpen U₀) (hU : U ≤ U₀) (h₀ : centre ξ₀ ∈ U) {W : X.Opens} (hW : IsAffineOpen W)
    (hWU : W ≤ f ⁻¹ᵁ U₀) (h : centre ξ ∈ W) (θ : Ω)
    (hr : ∀ a, ∃ G : Γ(Y, U)[X], eval₂ (fn.comp (val ξ₀ U h₀)) θ G = val ξ W h a) (p : Sp ℂ ⟶ Y)
    (hp : centre p ∈ U) (θ₀ : ℂ)
    (key : ∀ G : Γ(Y, U)[X], eval₂ (fn.comp (val ξ₀ U h₀)) θ G = 0 → eval₂ (val p U hp) θ₀ G = 0) :
    ∃ z : Sp ℂ ⟶ X, centre z ∈ W ∧ z ≫ f = p ∧ ∀ G : Γ(Y, U)[X],
      eval₂ (fn.comp (val ξ₀ U h₀)) θ G ∈ regAt ξ ⟨centre z, hall _⟩ →
        ValAt ξ z (eval₂ (fn.comp (val ξ₀ U h₀)) θ G) (eval₂ (val p U hp) θ₀ G) := by
  let ev : Γ(Y, U)[X] →+* Ω := eval₂RingHom (fn.comp (val ξ₀ U h₀)) θ
  let ev₀ : Γ(Y, U)[X] →+* ℂ := eval₂RingHom (val p U hp) θ₀
  let φ : ev.range →+* ℂ := RingHom.liftOfSurjective ev.rangeRestrict ev.rangeRestrict_surjective
    ⟨ev₀, fun G hG => key G (congrArg Subtype.val (RingHom.mem_ker.1 hG))⟩
  have hφ : ∀ G, φ (ev.rangeRestrict G) = ev₀ G := fun G => RingHom.liftOfRightInverse_comp_apply _ _ _ _ G
  let χ : Γ(X, W) →+* ℂ := φ.comp ((val ξ W h).codRestrict ev.range hr)
  have hχ : ∀ a G, ev G = val ξ W h a → χ a = ev₀ G := fun a G e => by
    rw [← hφ]
    exact congrArg φ (Subtype.ext e.symm)
  obtain ⟨z, hz, hv⟩ := exists_of_hom hW χ
  refine ⟨z, hz, eq_of_val hU₀ (hWU hz) (hU hp) fun r => ?_, fun G hG => ?_⟩
  · refine (val_comp z f U₀ W hWU hz _ r).symm.trans ?_
    rw [hv, hχ _ (C ((Y.presheaf.map (homOfLE hU).op).hom r))]
    · simp only [ev₀, coe_eval₂RingHom, eval₂_C]
      exact val_res p hU hp r
    · rw [val_pull hdom U₀ (hU h₀) W hWU h]
      simp only [ev, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply]
      exact congrArg fn (val_res ξ₀ hU h₀ r)
  · obtain ⟨g, hg⟩ := hG
    obtain ⟨a, b, hb, hab⟩ := exists_frac hW z hz g
    refine ⟨hall _, g, hg, ?_⟩
    have e1 : (Scheme.stalkClosedPointTo z).hom g * val z W hz b = val z W hz a :=
      (map_mul _ _ _).symm.trans (congrArg (Scheme.stalkClosedPointTo z).hom hab)
    have e2 : ev G * val ξ W h b = val ξ W h a := by
      have := congrArg (genMap ξ ⟨centre z, hall _⟩) hab
      rw [map_mul, genMap_germ' ⟨centre z, hall _⟩ W hz h, genMap_germ' ⟨centre z, hall _⟩ W hz h, hg] at this
      exact this
    obtain ⟨Gb, hGb⟩ := hr b
    have e3 : χ a = ev₀ G * χ b := by
      rw [hχ b Gb hGb, ← map_mul]
      exact hχ a _ (by rw [map_mul, ← e2]; exact congrArg _ hGb)
    rw [hv] at hb
    rw [hv, hv, e3] at e1
    exact mul_right_cancel₀ hb e1
end SheetDecomposition.Cov
