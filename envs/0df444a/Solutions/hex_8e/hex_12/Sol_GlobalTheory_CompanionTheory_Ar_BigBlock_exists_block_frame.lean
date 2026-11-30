-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BigBlock.exists_block_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:31.714029+00:00
-- url     : https://prove2.me/submissions/b8cd8982-70d3-4dcc-9947-486f46f06cc8

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_57.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundleStatement
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_e2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueLatOfChartBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_ef.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionSum
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BigBlock
namespace GlobalTheory.CompanionTheory.Ar.BigBlock
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (P Wv : Type) [AddCommGroup P] [Module Ω P] [AddCommGroup Wv] [Module Ω Wv] (i : Wv →ₗ[Ω] P) (A B : Lat ξ P) (Va Vb : Submodule Ω P) (N j : ℕ) (hj : j ≤ N), Function.Injective i → LinearMap.range i = Va ⊔ Vb → A.IsVB j Va → B.IsVB (N - j) Vb → (Lat.comap (fun p => A p ⊔ B p) i).IsVB N ⊤ → ∀ p : Cpt ξ, ∃ U : X.Opens, p.1 ∈ U ∧ ∃ b : Fin N → Wv, Submodule.span Ω (Set.range b) = ⊤ ∧ Submodule.span Ω (Set.range (b ∘ headIdx hj)) = Va.comap i ∧ (∀ a, i (b (tailIdx hj a)) ∈ Vb) ∧ ∀ q : Cpt ξ, q.1 ∈ U → (Lat.comap (fun p => A p ⊔ B p) i).IsFrameAt b q ∧ B.IsFrameAt (fun a => i (b (tailIdx hj a))) q := by
  intro X Ω _ ξ P Wv _ _ _ _ i A B Va Vb N j hj hinj hrange hA hB hL p
  obtain ⟨U1, hp1, b1, hs1, hf1⟩ := hA p trivial
  obtain ⟨U2, hp2, b2, hs2, hf2⟩ := hB p trivial
  obtain ⟨U3, hp3, b3, hs3, hf3⟩ := hL p trivial
  have hli3 := (hf3 p trivial hp3).1
  let B3 := Module.Basis.mk hli3 hs3.ge
  have : Module.Finite Ω Wv := Module.Finite.of_basis B3
  have hfin : Module.finrank Ω Wv = N := by simpa using Module.finrank_eq_card_basis B3
  let v : Fin N → P := fun k => if h : (k : ℕ) < j then b1 ⟨k, h⟩ else b2 ⟨k - j, by have := k.2; omega⟩
  have hvh : ∀ a, v (headIdx hj a) = b1 a := fun a => by
    have h : ((headIdx hj a : Fin N) : ℕ) < j := a.2
    simp only [v, dif_pos h]
    rfl
  have hvt : ∀ a, v (tailIdx hj a) = b2 a := fun a => by
    have h : ¬ ((tailIdx hj a : Fin N) : ℕ) < j := by simp [tailIdx]
    simp only [v, dif_neg h]
    congr 1
    ext
    simp [tailIdx]
  have hcase : ∀ k : Fin N, (∃ a, k = headIdx hj a) ∨ ∃ a, k = tailIdx hj a := fun k => by
    by_cases h : (k : ℕ) < j
    · exact Or.inl ⟨⟨k, h⟩, by ext; rfl⟩
    · exact Or.inr ⟨⟨k - j, by have := k.2; omega⟩, by ext; simp [tailIdx]; omega⟩
  have hspanv : Submodule.span Ω (Set.range v) = Va ⊔ Vb := by
    refine le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ ?_)
    · rintro _ ⟨k, rfl⟩
      rcases hcase k with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [hvh]
        exact Submodule.mem_sup_left (hs1 ▸ Submodule.subset_span ⟨a, rfl⟩)
      · rw [hvt]
        exact Submodule.mem_sup_right (hs2 ▸ Submodule.subset_span ⟨a, rfl⟩)
    · rw [← hs1]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨headIdx hj a, hvh a⟩
    · rw [← hs2]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨tailIdx hj a, hvt a⟩
  have hrank : Module.finrank Ω (Submodule.span Ω (Set.range v)) = N := by
    rw [hspanv, ← hrange, LinearMap.finrank_range_of_inj hinj, hfin]
  have hliv : LinearIndependent Ω v :=
    linearIndependent_iff_card_eq_finrank_span.2 (by simpa [Set.finrank] using hrank.symm)
  have hpre : ∀ k, ∃ w, i w = v k := fun k => by
    have h : v k ∈ LinearMap.range i := by
      rw [hrange, ← hspanv]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact h
  choose b hb using hpre
  have hlib : LinearIndependent Ω b := LinearIndependent.of_comp i (by
    have : (i ∘ b) = v := funext hb
    rw [show (⇑i ∘ b) = v from this]
    exact hliv)
  have hspanb : Submodule.span Ω (Set.range b) = ⊤ :=
    hlib.span_eq_top_of_card_eq_finrank' (by simp [hfin])
  refine ⟨U1 ⊓ U2, ⟨hp1, hp2⟩, b, hspanb, ?_, fun a => ?_, fun q hq => ?_⟩
  · have hm : (Submodule.span Ω (Set.range (b ∘ headIdx hj))).map i = Va := by
      rw [Submodule.map_span, ← Set.range_comp, ← hs1]
      congr 2
      funext a
      simp [hb, hvh]
    rw [← hm, Submodule.comap_map_eq_of_injective hinj]
  · rw [hb, hvt, ← hs2]
    exact Submodule.subset_span ⟨a, rfl⟩
  · have e1 := (hf1 q trivial hq.1).2
    have e2 := (hf2 q trivial hq.2).2
    have hsum : A q ⊔ B q =
        (Submodule.span (regAt ξ q) (Set.range b)).map (i.restrictScalars (regAt ξ q)) := by
      rw [Submodule.map_span, e1, e2]
      refine le_antisymm (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
      · rintro _ ⟨a, rfl⟩
        exact Submodule.subset_span ⟨b (headIdx hj a), ⟨_, rfl⟩, by simp [hb, hvh]⟩
      · rintro _ ⟨a, rfl⟩
        exact Submodule.subset_span ⟨b (tailIdx hj a), ⟨_, rfl⟩, by simp [hb, hvt]⟩
      · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        show i (b k) ∈ _
        rw [hb]
        rcases hcase k with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · rw [hvh]
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)
        · rw [hvt]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩)
    refine ⟨⟨hlib, ?_⟩, ?_, ?_⟩
    · show (A q ⊔ B q).comap (i.restrictScalars (regAt ξ q)) = _
      rw [hsum]
      exact Submodule.comap_map_eq_of_injective (show Function.Injective (i.restrictScalars (regAt ξ q)) from hinj) _
    · have : (fun a => i (b (tailIdx hj a))) = b2 := funext fun a => by rw [hb, hvt]
      rw [this]
      exact (hf2 q trivial hq.2).1
    · have : (fun a => i (b (tailIdx hj a))) = b2 := funext fun a => by rw [hb, hvt]
      rw [this]
      exact e2
end GlobalTheory.CompanionTheory.Ar.BigBlock
