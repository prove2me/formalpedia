-- Prove2me | solution 1 for GlobalTheory.DetExtend.lieMult_iff_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:28:16.674623+00:00
-- url     : https://prove2.me/submissions/5de3a480-be7a-4588-8b05-910c27d53b86

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_4a.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankPf
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Theorems.hex_45.hex_7f.Thm_GlobalTheory_LiePull_basis_transport
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_eb.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_Chart_mem_eigLat_iff
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_2b.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_eig_iff
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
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
open GlobalTheory GlobalTheory.DetExtend
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD tvec tmap eigLat IsUnivChart)
namespace GlobalTheory.DetExtend
theorem _root_.solution {k : Type} [Field k] {O : Type} [CommRing O] {G : Over (Sp k)} [GrpObj G]
    (act : OAct O G) [∀ a, IsMonHom (act.act a)] {n : ℕ}
    {x : ∀ m : ℕ, Chart.sp (R₀ := k) (Chart.JetR k (Fin n) m) ⟶ G} (hx : IsUnivChart G n x)
    (τ : O →+* k) (N : ℕ) :
    LieMult act (𝟙 (Sp k)) τ N ↔ Module.finrank k (eigLat hx act.act (fun a => τ a)) = N := by
  let j : epsPt (𝟙 (Sp k)) ≅ epsR k := Over.isoMk (Iso.refl _) (by simp)
  let e : (epsPt (𝟙 (Sp k)) ⟶ G) ≃* (epsR k ⟶ G) :=
    MulEquiv.ofBijective (preHom j.inv) (j.symm.homCongr (Iso.refl G)).symm.bijective
  have he : ∀ w, (e w).left = w.left := fun w => Category.id_comp _
  have he' : ∀ w, (e.symm w).left = w.left := fun w => by rw [← he, e.apply_symm_apply]
  have one : (1 : Over.mk (𝟙 (Sp k)) ⟶ G).left = η[G].left := Category.id_comp _
  let P : (epsR k ⟶ G) → Prop := fun w => IsTangent w ∧ ∀ a, w ≫ act.act a = Chart.spMap (scaleD (τ a)) ≫ w
  have hP : ∀ w, IsLieEigen act (𝟙 _) τ w ↔ P (e w) := fun w =>
    and_congr (by rw [IsTangent, he, one]) (forall_congr' fun a => by
      rw [Over.OverMorphism.ext_iff, Over.comp_left, Over.comp_left, Over.comp_left, he]
      rfl)
  have key : LieMult act (𝟙 (Sp k)) τ N ↔ ∃ v : Fin N → (epsR k ⟶ G), (∀ i, P (v i)) ∧
      ∀ w, P w → ∃! c : Fin N → k, IsLieComb c v w :=
    ⟨LiePull.basis_transport e (P := IsLieEigen act (𝟙 _) τ) (Q := P)
      (R := fun c u v => u.left = spMap (epsScale c) ≫ v.left)
      (R' := fun c u v => u.left = spMap (epsScaleR c) ≫ v.left) hP
      (fun c u v => by rw [he, he]; rfl) N,
    LiePull.basis_transport e.symm (Q := IsLieEigen act (𝟙 _) τ) (P := P)
      (R' := fun c u v => u.left = spMap (epsScale c) ≫ v.left)
      (R := fun c u v => u.left = spMap (epsScaleR c) ≫ v.left)
      (fun w => by rw [hP, e.apply_symm_apply]) (fun c u v => by rw [he', he']; rfl) N⟩
  have mem : ∀ c, c ∈ eigLat hx act.act (fun a => τ a) ↔ P (tvec (x := x) c) := fun c => by
    rw [Chart.mem_eigLat_iff]
    exact ⟨fun h => ⟨(Chart.isTan_iff _).1 (Chart.isTan_tvec hx c), fun a => (Chart.tvec_eig_iff hx _ _ _).2 (h a)⟩,
      fun h a => (Chart.tvec_eig_iff hx _ _ _).1 (h.2 a)⟩
  have ex : ∀ w, P w → ∃ c : eigLat hx act.act (fun a => τ a), w = tvec (x := x) c := fun w hw => by
    have h : w = tvec (x := x) _ := Chart.tcoord_spec hx w ((Chart.isTan_iff _).2 hw.1)
    exact ⟨⟨_, (mem _).2 (h ▸ hw)⟩, h⟩
  have comb : ∀ (b : Fin N → eigLat hx act.act (fun a => τ a)) (c : eigLat hx act.act (fun a => τ a))
      (d : Fin N → k), IsLieComb d (fun i => tvec (x := x) (b i)) (tvec (x := x) c) ↔
        Fintype.linearCombination k b d = c := fun b c d => by
    refine (Chart.isLieComb_iff d _ _).trans ?_
    obtain ⟨h, E⟩ := Chart.prodPts_tan hx d (fun i => tvec (x := x) (b i)) fun i => Chart.isTan_tvec hx _
    have E' : prodPts d (fun i => tvec (x := x) (b i)) = tvec (x := x) _ := Chart.tcoord_spec hx _ h
    rw [E', E, Subtype.ext_iff, Fintype.linearCombination_apply]
    simp only [Chart.tcoord_tvec, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
    exact ⟨fun h => (Chart.tvec_inj hx h).symm, fun h => by rw [h]⟩
  rw [key]
  constructor
  · rintro ⟨v, hv, H⟩
    choose b hb using fun i => ex _ (hv i)
    obtain rfl : v = fun i => tvec (x := x) (b i) := funext hb
    rw [← (LinearEquiv.ofBijective (Fintype.linearCombination k b) ((Function.bijective_iff_existsUnique _).2
      fun c => (existsUnique_congr (comb b c)).1 (H _ ((mem _).1 c.2)))).finrank_eq, Module.finrank_fin_fun]
  · intro h
    let b := Module.finBasisOfFinrankEq _ _ h
    refine ⟨fun i => tvec (x := x) (b i), fun i => (mem _).1 (b i).2, fun w hw => ?_⟩
    obtain ⟨c, rfl⟩ := ex w hw
    refine (existsUnique_congr (comb b c)).2 ((Function.bijective_iff_existsUnique _).1 ?_ _)
    convert b.equivFun.symm.bijective using 1
    ext r
    simp [Fintype.linearCombination_apply]
end GlobalTheory.DetExtend
