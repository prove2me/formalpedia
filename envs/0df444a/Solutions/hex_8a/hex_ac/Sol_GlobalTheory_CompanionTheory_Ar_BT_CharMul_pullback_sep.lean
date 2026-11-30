-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharMul.pullback_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:51:24.139957+00:00
-- url     : https://prove2.me/submissions/4c7de96e-2d15-4f20-94bb-f2056c6cf845

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Theorems.hex_da.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharMul_tensor_sep
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharMul
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.CompanionTheory.Ar.BT.CharMul
theorem _root_.solution {K B₁ B₂ I J : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing B₁] [CommRing B₂] [Algebra R B₁] [Algebra R B₂] [Module.Flat R B₁]
    [Finite I] [Finite J] (e : I → B₁ →ₐ[R] K) (f : J → B₂ →ₐ[R] K)
    (he : ∀ b, (∀ i, e i b = 0) → b = 0) (hf : ∀ b, (∀ j, f j b = 0) → b = 0)
    (a₁ : Spec (CommRingCat.of B₁) ⟶ Spec (CommRingCat.of R))
    (a₂ : Spec (CommRingCat.of B₂) ⟶ Spec (CommRingCat.of R))
    (h₁ : a₁ = Spec.map (CommRingCat.ofHom (algebraMap R B₁)))
    (h₂ : a₂ = Spec.map (CommRingCat.ofHom (algebraMap R B₂)))
    (u : Γ(pullback a₁ a₂, ⊤))
    (hz : ∀ i j (w : Spec (CommRingCat.of K) ⟶ pullback a₁ a₂),
      w ≫ pullback.fst a₁ a₂ = Spec.map (CommRingCat.ofHom (e i).toRingHom) →
      w ≫ pullback.snd a₁ a₂ = Spec.map (CommRingCat.ofHom (f j).toRingHom) → w.appTop u = 0) :
    u = 0 := by
  subst h₁ h₂
  set iso := pullbackSpecIso R B₁ B₂ with hiso
  let x : B₁ ⊗[R] B₂ := (Scheme.ΓSpecIso (CommRingCat.of (B₁ ⊗[R] B₂))).hom (iso.inv.appTop u)
  have x0 : x = 0 := by
    refine tensor_sep e f he hf x fun i j => ?_
    let pm := Algebra.TensorProduct.productMap (e i) (f j)
    let w : Spec (CommRingCat.of K) ⟶ _ := Spec.map (CommRingCat.ofHom pm.toRingHom) ≫ iso.inv
    have hw1 : w ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (e i).toRingHom) := by
      simp only [w, Category.assoc, hiso, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext b
      simp [pm]
    have hw2 : w ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (f j).toRingHom) := by
      simp only [w, Category.assoc, hiso, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext b
      simp [pm]
    have h0 := hz i j w hw1 hw2
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of K)).hom (w.appTop u) = pm x := by
      have := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom pm.toRingHom)) (iso.inv.appTop u))
      simp only [w, Scheme.Hom.comp_appTop]
      exact this
    rw [h0, map_zero] at h1
    exact h1.symm
  have h2 : iso.inv.appTop u = 0 := by
    have := congr((Scheme.ΓSpecIso (CommRingCat.of (B₁ ⊗[R] B₂))).inv $x0)
    simpa [x] using this
  have h3 : u = iso.hom.appTop (iso.inv.appTop u) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, iso.hom_inv_id]
    simp
  rw [h3, h2, map_zero]
end GlobalTheory.CompanionTheory.Ar.BT.CharMul
