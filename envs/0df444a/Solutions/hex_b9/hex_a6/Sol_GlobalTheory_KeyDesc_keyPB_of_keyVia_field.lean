-- Prove2me | solution 1 for GlobalTheory.KeyDesc.keyPB_of_keyVia_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:39:29.14713+00:00
-- url     : https://prove2.me/submissions/6deda875-e472-49ea-a43a-43bc91be02ed

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_b1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsLocalModelOfIntegral
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_f5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBOfKeyViaField
import Theorems.hex_02.hex_da.Thm_GlobalTheory_KeyDesc_spMap_comp
import Theorems.hex_27.hex_71.Thm_GlobalTheory_KeyDesc_dualMapR_algebraMap
import Theorems.hex_88.hex_a8.Thm_GlobalTheory_KeyDesc_dualMapR_eps
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_KeyCancel_appLE_eq_iff_stalk
import Theorems.hex_1f.hex_0c.Thm_GlobalTheory_KeyCancel_dualNumber_ringHom_ext
import Theorems.hex_15.hex_e6.Thm_GlobalTheory_KeyPow_exists_rescale
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_7d.hex_d8.Thm_GlobalTheory_Spread_tangent_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyDesc
open GlobalTheory.KeyCancel
namespace GlobalTheory.KeyDesc
theorem _root_.solution : ∀ (R k K : Type) [CommRing R] [Field k] [Field K] (α : R →+* k) (β : k →+* K)
    (y : KeyIn R) (z : KeyIn k) (x : KeyIn K) (φ : x.P.A.left ⟶ z.P.A.left) (w₀ : LB.Iso x.P.L (z.P.L.pull φ))
    (ψ : z.P.A.left ⟶ y.P.A.left) (w₁ : LB.Iso x.P.L (y.P.L.pull (φ ≫ ψ))), KeyVia x z β φ w₀ →
    KeyVia x y (β.comp α) (φ ≫ ψ) w₁ → IsGrpPullback z.P.A y.P.A (spMap α) ψ → LBIso z.P.L (y.P.L.pull ψ) →
    KeyPB z y α := by
  intro R k K _ _ _ α β y z x φ w₀ ψ w₁ ⟨he₀, hg₀, F₀, hc₀, hw₀, hr₀, hs₀, hF₀, hFe₀, hv₀⟩
    ⟨he₁, hg₁, F₁, hc₁, hw₁, hr₁, hs₁, hF₁, hFe₁, hv₁⟩ hψ ⟨u, hu⟩
  have he : eSec z.P.A ≫ ψ = spMap α ≫ eSec y.P.A := PolBaseChange.eSec_comm hψ
  obtain ⟨w, g, m⟩ := KeyPow.exists_rescale y.P.isLB z.P.isLB ((isGen_iff u).1 hu) (p := z.P.A.hom)
    (Over.w η[z.P.A]) he z.rig_gen y.rig_gen
  have g₀ := (isGen_iff w₀).1 hw₀
  obtain ⟨w₂, T⟩ := exists_comp z.P.isLB w w₀ g g₀ y.P.isLB x.P.isLB
  have r₀ := (maps_iff w₀ _ (fun _ => eSec z.P.A) _ x.rig z.rig (spMap β) _ (rigPull_le φ (spMap β) he₀ z.P.L)
    (fun _ => rfl)).1 hr₀
  have r₂ := T.pmaps_comp z.P.isLB (fun _ => he₀) m r₀
  rw [← spMap_comp] at r₂
  obtain rfl : w₂ = w₁ := rigidified_iso_unique globalFns_holds x.P y.P.isLB (φ ≫ ψ) w₂ w₁
    ((isGen_iff _).2 (T.pgen_comp z.P.isLB g g₀)) hw₁ x.rig _
    ((maps_iff w₂ _ (fun _ => eSec y.P.A) _ x.rig y.rig (spMap (β.comp α)) _
      (rigPull_le (φ ≫ ψ) (spMap (β.comp α)) he₁ y.P.L) (fun _ => rfl)).2 r₂) hr₁
  have := z.P.isAb.smooth
  have := y.P.isAb.proper
  have : IsSchemeTheoreticallyDominant (spMap β) :=
    ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective (CommRingCat.ofHom β) β.injective
  have : IsSchemeTheoreticallyDominant φ := .of_isPullback hc₀.1.flip
  have : QuasiCompact φ := MorphismProperty.of_isPullback (P := @QuasiCompact) hc₀.1.flip inferInstance
  obtain rfl : F₀ = Chart.dualMapR β := dualNumber_ringHom_ext
    (fun a => (hF₀ a).trans (dualMapR_algebraMap β a).symm) (hFe₀.trans (dualMapR_eps β).symm)
  obtain rfl : F₁ = (Chart.dualMapR β).comp (Chart.dualMapR α) := dualNumber_ringHom_ext
    (fun a => by rw [hF₁, RingHom.comp_apply, RingHom.comp_apply, dualMapR_algebraMap, dualMapR_algebraMap])
    (by rw [hFe₁, RingHom.comp_apply, dualMapR_eps, dualMapR_eps])
  refine ⟨ψ, he, w, hg₀.symm.trans hg₁, Chart.dualMapR α, hψ, (isGen_iff w).2 g,
    (maps_iff w _ (fun _ => eSec y.P.A) _ z.rig y.rig (spMap α) _ (rigPull_le ψ (spMap α) he y.P.L)
      (fun _ => rfl)).2 m, fun j i hle => φ.app_injective _ (fn_ext fun q hq => ?_), dualMapR_algebraMap α,
    dualMapR_eps α, fun i => ?_⟩
  · have hq' : φ ((𝟙 x.P.A.left : _ ⟶ _) q) ∈ (y.P.L.pull ψ).U j ⊓ z.P.L.U i := hq
    obtain ⟨l, hl⟩ := exists_chart x.P.isLB q
    have a := (appLE_eq_iff_stalk w₀ z.th x.th).1 hs₀ _ (𝟙 _) q i l hq'.2 hl
    have b := (appLE_eq_iff_stalk w₂ y.th x.th).1 hs₁ _ (𝟙 _) q (j PUnit.unit) l ((mem_pull (F := ψ)).1 hq'.1) hl
    rw [T _ (𝟙 _) q (j PUnit.unit) i l (mem_pull.1 hq'.1) hq'.2 hl, Units.val_mul, _root_.mul_assoc, ← a,
      ← Category.assoc] at b
    refine (gs_pull (𝟙 _) φ q _ hq' _).trans (Eq.trans ?_ (gs_pull (𝟙 _) φ q _ hq' _).symm)
    refine (gs_appLE ψ _ _ hle (𝟙 _ ≫ φ) q hq' _).trans (b.trans ?_)
    rw [gs_mul (𝟙 _ ≫ φ) q _ hq', gs_res (𝟙 _ ≫ φ) q _ hq']
    exact congrArg (· * _) (gs_unit (𝟙 _ ≫ φ) q _ hq' _).symm
  · refine Spread.tangent_ext β β.injective y.P.A.hom ?_ ?_
    · rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w, Category.assoc, Over.w]
      show spMap _ ≫ spMap _ = spMap _ ≫ spMap _
      rw [← spMap_comp, ← spMap_comp]
      congr 1
      exact RingHom.ext fun a => (dualMapR_algebraMap α a).symm
    · have a := hv₀ (i.cast hg₀.symm)
      have b := hv₁ (i.cast hg₀.symm)
      rw [← Category.assoc, a, spMap_comp, Category.assoc, Category.assoc] at b
      exact b
end GlobalTheory.KeyDesc
