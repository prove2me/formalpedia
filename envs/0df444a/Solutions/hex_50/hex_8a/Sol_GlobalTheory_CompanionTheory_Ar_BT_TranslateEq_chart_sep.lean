-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.chart_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:18:47.72393+00:00
-- url     : https://prove2.me/submissions/dae7f90f-f0ec-45ef-b2e2-723a2df9f4ca

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution [Finite T] (Γ : QFGroup R T) (B : Type) [CommRing B] [Algebra R B]
    (c : Spec (CommRingCat.of B) ⟶ Γ.G.left) [IsOpenImmersion c]
    (hc : c ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    ∃ (I : Type) (_ : Finite I) (τ : I → T) (e : I → B →ₐ[R] FractionRing R),
      (∀ i, Spec.map (CommRingCat.ofHom (e i).toRingHom) ≫ c = (Γ.pt (τ i)).left) ∧
      ∀ b, (∀ i, e i b = 0) → b = 0 := by
  classical
  let I := {t : T // Set.range (Γ.pt t).left ⊆ Set.range c}
  have lift : ∀ i : I, ∃ e : B →ₐ[R] FractionRing R,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ c = (Γ.pt i.1).left := by
    intro i
    let g := IsOpenImmersion.lift c (Γ.pt i.1).left i.2
    have hg : g ≫ c = (Γ.pt i.1).left := IsOpenImmersion.lift_fac _ _ _
    let φ : B →+* FractionRing R := (Spec.preimage g).hom
    have hφ : Spec.map (CommRingCat.ofHom φ) = g := Spec.map_preimage g
    have hcomp : φ.comp (algebraMap R B) = algebraMap R (FractionRing R) := by
      have h1 : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap R B))) =
          Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, hφ, ← hc, ← Category.assoc, hg]
        exact Over.w (Γ.pt i.1)
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    refine ⟨{ φ with commutes' := fun r => congr($hcomp r) }, ?_⟩
    exact (congrArg (· ≫ c) hφ).trans hg
  choose e he using lift
  refine ⟨I, inferInstance, Subtype.val, e, he, fun b hb => ?_⟩
  haveI : Flat Γ.G.hom := Γ.flat
  haveI : Module.Flat R B := by
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R B))) := hc ▸ inferInstance
    rw [Flat.SpecMap_iff] at this
    exact (RingHom.flat_algebraMap_iff).1 this
  haveI : IsReduced (pullback Γ.G.hom (genPt R).hom) := Γ.gen_reduced
  have hred : _root_.IsReduced (B ⊗[R] FractionRing R) := by
    have h1 : IsReduced (pullback (c ≫ Γ.G.hom) (genPt R).hom) :=
      isReduced_of_isOpenImmersion ((pullbackRightPullbackFstIso Γ.G.hom (genPt R).hom c).inv ≫ pullback.snd _ _)
    rw [hc] at h1
    have h2 : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))) := h1
    have h3 := isReduced_of_isOpenImmersion (pullbackSpecIso R B (FractionRing R)).inv
    exact (affine_isReduced_iff _).1 h3
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] FractionRing R) :=
    Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective R (FractionRing R))
  apply hinj
  rw [map_zero]
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun Q hQ => ?_)
  let P : Spec (CommRingCat.of B) := PrimeSpectrum.comap
    (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] FractionRing R).toRingHom ⟨Q, hQ⟩
  have hP : (Γ.G.hom (c P)).asIdeal = ⊥ := by
    rw [← Scheme.Hom.comp_apply, hc]
    refine eq_bot_iff.2 fun r hr => ?_
    have h1 : (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] FractionRing R) (algebraMap R B r) ∈ Q := hr
    rw [AlgHom.commutes, ← (Algebra.TensorProduct.includeRight :
      FractionRing R →ₐ[R] B ⊗[R] FractionRing R).commutes] at h1
    by_contra h0
    have h2 : algebraMap R (FractionRing R) r ≠ 0 := fun h =>
      h0 ((injective_iff_map_eq_zero _).1 (IsFractionRing.injective R (FractionRing R)) r h)
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ((Ne.isUnit h2).map _))
  obtain ⟨t, x, hx⟩ := Γ.pt_onto _ hP
  have hr : Set.range (Γ.pt t).left ⊆ Set.range c := by
    rintro _ ⟨y, rfl⟩
    exact ⟨P, by rw [← hx, Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) x y]⟩
  have hPx : Spec.map (CommRingCat.ofHom (e ⟨t, hr⟩).toRingHom) x = P :=
    c.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, he, hx])
  have hbP : b ∈ P.asIdeal := by
    rw [← hPx]
    change e ⟨t, hr⟩ b ∈ PrimeSpectrum.asIdeal x
    rw [hb]
    exact Ideal.zero_mem _
  exact hbP
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
