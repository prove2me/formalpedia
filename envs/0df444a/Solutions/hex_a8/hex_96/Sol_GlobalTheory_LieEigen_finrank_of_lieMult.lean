-- Prove2me | solution 1 for GlobalTheory.LieEigen.finrank_of_lieMult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:43:57.285537+00:00
-- url     : https://prove2.me/submissions/68668589-fe3f-4eb6-8213-9c43d84df2bc

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_LieEigen_prodPts_smul
import Theorems.hex_9d.hex_e1.Thm_GlobalTheory_LieEigen_isTangent_prodPts
import Theorems.hex_ea.hex_a9.Thm_GlobalTheory_LieEigen_exists_prodPts
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_LieEigen_prodPts_injective
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_LieEigen_prodPts_prodPts
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_7f.Thm_GlobalTheory_LiePull_basis_transport
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD)
namespace GlobalTheory.LieEigen
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] {k : Type} [Field k]
    {G' : Over (Sp k)} [GrpObj G'] [IsCommMonObj G'] {x : Sp k ⟶ S} {φ : G'.left ⟶ G.left}
    (h : IsGrpPullback G' G x φ) {n : ℕ} {v : Fin n → (epsR k ⟶ G')} (hv : IsLieBasis v)
    {O : Type} [CommRing O] {act : OAct O G} {act' : OAct O G'}
    (ha : ∀ a, (act'.act a).left ≫ φ = φ ≫ (act.act a).left)
    {ρ : O →+* Module.End k (Fin n → k)} (hρ : ∀ a c, prodPts (ρ a c) v = prodPts c v ≫ act'.act a)
    {τ : O →+* k} {N : ℕ} (hN : LieMult act x τ N) :
    Module.finrank k (EigenSplit.eigenSub ρ τ) = N := by
  have hN' : LieMult act' (𝟙 _) τ N :=
    (LiePull.lieMult_pull O _ _ G G' x φ act act' h ha k (𝟙 _) τ N).2 (by rwa [Category.id_comp])
  let j : epsPt (𝟙 (Sp k)) ≅ epsR k := Over.isoMk (Iso.refl _) (by simp)
  let e : (epsPt (𝟙 (Sp k)) ⟶ G') ≃* (epsR k ⟶ G') :=
    MulEquiv.ofBijective (preHom j.inv) (j.symm.homCongr (Iso.refl G')).symm.bijective
  have he : ∀ w, (e w).left = w.left := fun w => Category.id_comp _
  have one : (1 : Over.mk (𝟙 (Sp k)) ⟶ G').left = η[G'].left := Category.id_comp _
  obtain ⟨w, hw, H⟩ := LiePull.basis_transport e (P := IsLieEigen act' (𝟙 _) τ)
    (R := fun c u v => u.left = spMap (epsScale c) ≫ v.left)
    (R' := fun c u v => u.left = spMap (epsScaleR c) ≫ v.left)
    (Q := fun w => IsTangent w ∧ ∀ a, w ≫ act'.act a = Chart.spMap (scaleD (τ a)) ≫ w)
    (fun w => and_congr (by rw [IsTangent, he, one]) (forall_congr' fun a => by
      rw [Over.OverMorphism.ext_iff, Over.comp_left, Over.comp_left, Over.comp_left, he]
      rfl))
    (fun c u v => by rw [he, he]; rfl) N hN'
  have mem : ∀ c, c ∈ EigenSplit.eigenSub ρ τ ↔
      ∀ a, prodPts c v ≫ act'.act a = Chart.spMap (scaleD (τ a)) ≫ prodPts c v := fun c => by
    rw [EigenSplit.mem_eigenSub]
    refine forall_congr' fun a => ?_
    rw [← hρ, ← prodPts_smul]
    exact (prodPts_injective hv).eq_iff.symm
  choose b hb using fun i => exists_prodPts hv (hw i).1
  obtain rfl : w = fun i => prodPts (b i) v := (funext hb).symm
  let b' : Fin N → EigenSplit.eigenSub ρ τ := fun i => ⟨b i, (mem _).2 (hw i).2⟩
  have key : ∀ c : EigenSplit.eigenSub ρ τ, ∃! d, Fintype.linearCombination k b' d = c := fun c => by
    refine (existsUnique_congr fun d => ?_).1 (H _ ⟨isTangent_prodPts hv.1 c, (mem _).1 c.2⟩)
    refine (Chart.isLieComb_iff d _ _).trans ?_
    rw [prodPts_prodPts hv.1, Subtype.ext_iff, Fintype.linearCombination_apply, eq_comm]
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
    exact (prodPts_injective hv).eq_iff
  rw [← (LinearEquiv.ofBijective _ ((Function.bijective_iff_existsUnique _).2 key)).finrank_eq,
    Module.finrank_fin_fun]
end GlobalTheory.LieEigen
