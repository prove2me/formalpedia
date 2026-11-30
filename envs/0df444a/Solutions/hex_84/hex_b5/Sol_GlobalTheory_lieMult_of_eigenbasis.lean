-- Prove2me | solution 1 for GlobalTheory.lieMult_of_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:51.336051+00:00
-- url     : https://prove2.me/submissions/f4e00e8b-3e87-4515-ba2e-48f23efa0b20

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_4a.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankPf
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_dd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueSumSingle
import Theorems.hex_30.hex_1c.Thm_GlobalTheory_LieEigenbasis_existsUnique_sum_single
import Theorems.hex_45.hex_7f.Thm_GlobalTheory_LiePull_basis_transport
import Theorems.hex_30.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_chart_of_basis
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_6e.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_eq
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_2b.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_eig_iff
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD tvec tmap)
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [Field k] (O : Type) [CommRing O] (G : Over (Sp k)) [GrpObj G] (act : OAct O G) (n : ℕ) (v : Fin n → (epsR k ⟶ G)) (τs : Fin n → (O →+* k)), Smooth G.hom → IsLieBasis v → (∀ i a, (v i ≫ act.act a).left = spMap (epsScale (τs i a)) ≫ (v i).left) → ∀ τ : O →+* k, LieMult act (𝟙 (Sp k)) τ (Nat.card {i // τs i = τ}) := by
  intro k _ O _ G _ act n v τs _ hv hτ τ
  have := act.hom
  obtain ⟨x, hx, hxv⟩ := Chart.chart_of_basis hv
  have hxv' : ∀ j, v j = tvec (x := x) (Pi.single j 1) := hxv
  have hdiag : ∀ a i, tmap hx (act.act a) (Pi.single i 1) = τs i a • (Pi.single i 1 : Fin n → k) :=
    fun a i => (Chart.tvec_eig_iff hx _ _ _).1 (by
      rw [← hxv']; exact Over.OverMorphism.ext (hτ i a))
  have hmap : ∀ a c i, tmap hx (act.act a) c i = τs i a * c i := fun a c i => by
    conv_lhs => rw [← Finset.univ_sum_single c]
    have : ∀ j, (Pi.single j (c j) : Fin n → k) = c j • (Pi.single j 1 : Fin n → k) := fun j => by
      rw [← Pi.single_smul, smul_eq_mul, _root_.mul_one]
    simp only [this, map_sum, map_smul, hdiag]
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  let N := Nat.card {i // τs i = τ}
  let q : Fin N ≃ {i // τs i = τ} := (Finite.equivFin _).symm
  let s : Fin N → Fin n := fun j => (q j).1
  have hs : Function.Injective s := Subtype.val_injective.comp q.injective
  have hpr : ∀ d : Fin N → k, prodPts d (fun j => v (s j)) =
      tvec (x := x) (∑ j, d j • (Pi.single (s j) 1 : Fin n → k)) := fun d => by
    have ht : ∀ j, Chart.IsTan (v (s j)) := fun j => (Chart.isTan_iff _).2 (hv.1 _)
    obtain ⟨h, e⟩ := Chart.prodPts_tan hx d (fun j => v (s j)) ht
    refine (Chart.tcoord_spec hx _ h).trans ?_
    change tvec (x := x) _ = _
    rw [e]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [Chart.tcoord_eq hx _ (ht j) _ (hxv _)]
  let j : epsPt (𝟙 (Sp k)) ≅ epsR k := Over.isoMk (Iso.refl _) (by simp)
  let e : (epsPt (𝟙 (Sp k)) ⟶ G) ≃* (epsR k ⟶ G) :=
    MulEquiv.ofBijective (preHom j.inv) (j.symm.homCongr (Iso.refl G)).symm.bijective
  have he : ∀ w, (e w).left = w.left := fun w => Category.id_comp _
  have he' : ∀ w, (e.symm w).left = w.left := fun w => by rw [← he, e.apply_symm_apply]
  have one : (1 : Over.mk (𝟙 (Sp k)) ⟶ G).left = η[G].left := Category.id_comp _
  refine LiePull.basis_transport e.symm (Q := IsLieEigen act (𝟙 _) τ)
    (R' := fun c u v => u.left = spMap (epsScale c) ≫ v.left)
    (R := fun c u v => u.left = spMap (epsScaleR c) ≫ v.left)
    (P := fun w => IsTangent w ∧ ∀ a, w ≫ act.act a = Chart.spMap (scaleD (τ a)) ≫ w)
    (fun w => and_congr (by rw [IsTangent, he', one]) (forall_congr' fun a => by
      rw [Over.OverMorphism.ext_iff, Over.comp_left, Over.comp_left, Over.comp_left, he']
      rfl))
    (fun c u v => by rw [he', he']; rfl) N ⟨fun j => v (s j), fun j => ⟨hv.1 _, fun a => ?_⟩, ?_⟩
  · have := hτ (s j) a
    rw [(q j).2] at this
    exact Over.OverMorphism.ext this
  · rintro w ⟨hw, hw'⟩
    have ht := (Chart.isTan_iff _).2 hw
    obtain ⟨c, rfl⟩ : ∃ c, w = tvec (x := x) c := ⟨_, Chart.tcoord_spec hx w ht⟩
    refine (existsUnique_congr fun d => ?_).1
      (LieEigenbasis.existsUnique_sum_single s hs c fun i hi => ?_)
    · refine Iff.trans ?_ (Chart.isLieComb_iff d _ _).symm
      rw [hpr]
      exact ⟨fun h => by rw [← h], Chart.tvec_inj hx⟩
    · by_contra hc
      refine hi ⟨q.symm ⟨i, RingHom.ext fun a => ?_⟩, by simp [s]⟩
      have := congrFun ((Chart.tvec_eig_iff hx _ _ _).1 (hw' a)) i
      rw [hmap] at this
      exact mul_right_cancel₀ hc this
end GlobalTheory
