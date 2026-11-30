-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.exists_ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:20.996612+00:00
-- url     : https://prove2.me/submissions/87bbcb1e-1504-447e-b8b7-046e60a69ba7

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_7f.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_image
import Theorems.hex_fd.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_exists_frac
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (C : Type) [CommRing C] [Algebra R C] (ev : C →ₐ[R] (T → R)) (τ : T → (C ≃+* C)), (∀ (t : T) (c : C) (h : T), ev (τ t c) h = ev c (t * h)) → ∀ (j : Γ.G.left ⟶ Spec (CommRingCat.of C)), IsOpenImmersion j → (∀ t : T, (Γ.pt t).left ≫ j = Spec.map (CommRingCat.ofHom ((algebraMap R (FractionRing R)).comp ((Pi.evalRingHom (fun _ : T => R) t).comp ev.toRingHom)))) → (∀ P : PrimeSpectrum C, ∃ (t : T) (g : Γ.G.left), ∀ c : C, c ∈ P.asIdeal ↔ τ t c ∈ (j g).asIdeal) → ∀ f ∈ Γ.btSet ⊤, ∃ c : C, ev c = f := by
  intro R _ _ T _ _ Γ C _ _ ev τ hτ j ho hpt hc f hf
  let I : Ideal C :=
    { carrier := {a | ∃ b, ev b = ev a * f}
      add_mem' := by
        rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
        exact ⟨b + b', by rw [map_add, map_add, hb, hb', add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨b, hb⟩
        exact ⟨c * b, by rw [smul_eq_mul, map_mul, map_mul, hb, _root_.mul_assoc]⟩ }
  by_cases hI : I = ⊤
  · obtain ⟨b, hb⟩ : (1 : C) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨b, by rw [hb, map_one, _root_.one_mul]⟩
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨t, g, hg⟩ := hc ⟨m, hm.isPrime⟩
  obtain ⟨U, hgU, s, hs⟩ := hf t g trivial
  obtain ⟨u, a, hu, H⟩ := exists_frac (j ''ᵁ U) ((j.appIso U).inv s) (j g) ⟨g, hgU, rfl⟩
  have key : ∀ h, ev a h = ev u h * f (t * h) := by
    intro h
    apply IsFractionRing.injective R (FractionRing R)
    obtain ⟨H0, H1⟩ := H (FractionRing R) ((algebraMap R (FractionRing R)).comp
      ((Pi.evalRingHom (fun _ : T => R) h).comp ev.toRingHom))
    by_cases h0 : algebraMap R (FractionRing R) (ev u h) = 0
    · rw [map_mul, h0, zero_mul]
      exact H0 h0
    · have H2 := H1 h0
      rw [← hpt h] at H2
      obtain ⟨hV, e⟩ := H2
      have hU : ⊤ ≤ (Γ.pt h).left ⁻¹ᵁ U := fun q hq => by
        obtain ⟨z, hz, hz'⟩ := hV hq
        have : z = (Γ.pt h).left q := j.isOpenEmbedding.injective (hz'.trans (Scheme.Hom.comp_apply _ _ _))
        rw [this] at hz
        exact hz
      rw [valAt_image j _ U hU, hs h hU] at e
      rw [map_mul, mul_comm]
      exact e.symm
  have hmem : (τ t).symm u ∈ m := hle ⟨(τ t).symm a, by
    funext z
    obtain ⟨z, rfl⟩ : ∃ y, z = t * y := ⟨t⁻¹ * z, by simp⟩
    rw [Pi.mul_apply, ← hτ, ← hτ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, key]⟩
  have := (hg _).1 hmem
  rw [RingEquiv.apply_symm_apply] at this
  exact absurd this hu
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
