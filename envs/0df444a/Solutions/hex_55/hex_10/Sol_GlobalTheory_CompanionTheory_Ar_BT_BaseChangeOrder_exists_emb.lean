-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:34:08.506497+00:00
-- url     : https://prove2.me/submissions/96d6eae0-6af4-4263-95e0-62169919ff0c

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_ba.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEqOfHopfEmbeddingStatement
import Definitions.hex_d7.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueBtOrderEmbeddingStatement
import Definitions.hex_26.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenImmersionStatement
import Definitions.hex_7d.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderScalarExtensionStatement
import Definitions.hex_34.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderNoetherianStatement
import Definitions.hex_62.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderBaseChangeGeneric
import Theorems.hex_0b.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_transl_apply
import Theorems.hex_ec.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_pt_comp_emb
import Theorems.hex_ac.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_BT_BaseChangeOrder_isPullback_spec
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7


attribute [local simp] GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder.transl_apply

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
variable [IsDomain R] {R' : Type} [CommRing R'] [IsDomain R'] [Algebra R R']
namespace GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
theorem _root_.solution {Γ : QFGroup R T} {Γ' : QFGroup R' T} {F : Γ'.G.left ⟶ Γ.G.left}
    (hbc : Γ'.IsBaseChange Γ (algebraMap R R') F) {A : Subalgebra R (T → R)} {A' : Subalgebra R' (T → R')}
    (hA : IsHopfOrder A) (hA' : IsHopfOrder A') (e : R' ⊗[R] A ≃ₐ[R'] A')
    (he : ∀ (a : A) (t : T), (e (1 ⊗ₜ a)).1 t = algebraMap R R' (a.1 t))
    {j : Γ.G.left ⟶ Spec (CommRingCat.of A)} (hj : Γ.IsEmb A j) (hopen : IsOpenImmersion j)
    (hcov : Γ.TranslatesCover A j ⊤) :
    ∃ j' : Γ'.G.left ⟶ Spec (CommRingCat.of A'), Γ'.IsEmb A' j' ∧ IsOpenImmersion j' ∧
      Γ'.TranslatesCover A' j' ⊤ := by
  have hsq := isPullback_spec e
  set ψ : A →+* A' := e.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight.toRingHom : A →+* R' ⊗[R] A) with hψ
  have hψt : ∀ (a : A) (t : T), (ψ a : T → R') t = algebraMap R R' ((a : T → R) t) := fun a t => he a t
  have hw : (F ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Γ'.G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [Category.assoc, hj.isOver, hbc.cart.w]
  let j' : Γ'.G.left ⟶ Spec (CommRingCat.of A') := hsq.lift (F ≫ j) Γ'.G.hom hw
  have hj1 : j' ≫ Spec.map (CommRingCat.ofHom ψ) = F ≫ j := hsq.lift_fst _ _ _
  have hj2 : j' ≫ Spec.map (CommRingCat.ofHom (algebraMap R' A')) = Γ'.G.hom := hsq.lift_snd _ _ _
  have hl : IsPullback F j' j (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_bot ?_ hj1.symm hsq
    rw [hj2, hj.isOver]
    exact hbc.cart
  have hj'open : IsOpenImmersion j' := MorphismProperty.of_isPullback hl hopen
  have hemb : Γ'.IsEmb A' j' := by
    refine ⟨hj2, fun t => ?_⟩
    apply hsq.hom_ext
    · rw [Category.assoc, hj1, pt_comp_emb hbc hj, ← Spec.map_comp]
      congr 1
      ext a
      simp [hψt]
    · rw [Category.assoc, hj2, ← Spec.map_comp, Over.w]
      congr 1
  refine ⟨j', hemb, hj'open, fun P => ?_⟩
  obtain ⟨t, g₀, -, hg₀⟩ := hcov (PrimeSpectrum.comap ψ P)
  have hcomm : ∀ a : A, transl hA' t⁻¹ (ψ a) = ψ (transl hA t⁻¹ a) := by
    intro a
    ext h
    simp [hψt]
  let P' : PrimeSpectrum A' := PrimeSpectrum.comap (transl hA' t⁻¹) P
  have hP' : j g₀ = Spec.map (CommRingCat.ofHom ψ) P' := by
    apply PrimeSpectrum.ext
    ext a
    have h1 := hg₀ (transl hA t⁻¹ a) a (fun h => by simp)
    change a ∈ (j g₀).asIdeal ↔ transl hA' t⁻¹ (ψ a) ∈ P.asIdeal
    rw [← h1, hcomm]
    rfl
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := j) (g := Spec.map (CommRingCat.ofHom ψ)) g₀ P' hP'
  have hg' : j' (hl.isoPullback.inv z) = P' := by
    rw [← Scheme.Hom.comp_apply, hl.isoPullback_inv_snd, hz]
  refine ⟨t, hl.isoPullback.inv z, trivial, fun f f' hf => ?_⟩
  rw [hg']
  change _ ↔ transl hA' t⁻¹ f' ∈ P.asIdeal
  have : transl hA' t⁻¹ f' = f := by
    ext h
    simp [hf]
  rw [this]
end GlobalTheory.CompanionTheory.Ar.BT.BaseChangeOrder
