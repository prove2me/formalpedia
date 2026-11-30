-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.isTensorOrder_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:52:01.957367+00:00
-- url     : https://prove2.me/submissions/9ef6a25b-3469-4a1b-95b7-b54cabe41278

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_89.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_exists_emb_baseChange
import Theorems.hex_80.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_ev_injective
import Theorems.hex_af.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_exists_ev_eq
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_BT_ValEmb_valAt_pull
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
theorem _root_.solution [Finite T] (Γ : QFGroup R T) (j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤)))
    (hj : Γ.IsEmb (Γ.btOrder ⊤) j) (ho : IsOpenImmersion j) (hc : Γ.TranslatesCover (Γ.btOrder ⊤) j ⊤)
    (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left)
    (hF : Γ'.IsBaseChange Γ (algebraMap R R') F) : IsTensorOrder (Γ.btOrder ⊤) (Γ'.btOrder ⊤) := by
  let ev : R' ⊗[R] (Γ.btOrder ⊤) →ₐ[R'] (T → R') :=
    Algebra.TensorProduct.lift (Algebra.ofId R' (T → R'))
      (Pi.algHom R _ fun t => (Algebra.ofId R R').comp (evalAt (Γ.btOrder ⊤) t)) fun _ _ => Commute.all _ _
  have hev : ∀ (r : R') (a : Γ.btOrder ⊤) (t : T), ev (r ⊗ₜ[R] a) t = r * algebraMap R R' (a.1 t) :=
    fun r a t => rfl
  let τ : T → (R' ⊗[R] (Γ.btOrder ⊤) ≃+* R' ⊗[R] (Γ.btOrder ⊤)) := fun t =>
    (Algebra.TensorProduct.congr (AlgEquiv.refl : R' ≃ₐ[R] R') (translate Γ t)).toRingEquiv
  have hτ1 : ∀ t (r : R') (a : Γ.btOrder ⊤), τ t (r ⊗ₜ[R] a) = r ⊗ₜ[R] translate Γ t a := fun t r a => rfl
  have hτ : ∀ t c h, ev (τ t c) h = ev c (t * h) := by
    intro t c h
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul r a => rw [hτ1, hev, hev]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ha, hb]
  obtain ⟨j', ho', hpt, hQ⟩ := exists_emb_baseChange R T Γ _ j hj ho R' Γ' F hF ev fun a t => by rw [hev, _root_.one_mul]
  have hcov : ∀ P : PrimeSpectrum (R' ⊗[R] (Γ.btOrder ⊤)), ∃ (t : T) (g : Γ'.G.left),
      ∀ c, c ∈ P.asIdeal ↔ τ t c ∈ (j' g).asIdeal := by
    intro P
    obtain ⟨t, g, -, hg⟩ := hc (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := Γ.btOrder ⊤)).toRingHom P)
    obtain ⟨g', hg'⟩ := hQ (PrimeSpectrum.comap (τ t).symm.toRingHom P) g fun a => by
      rw [← hg ((translate Γ t).symm a) a fun h =>
        congrArg (fun z : Γ.btOrder ⊤ => z.1 h) ((translate Γ t).apply_symm_apply a).symm]
      rfl
    refine ⟨t, g', fun c => ?_⟩
    rw [hg']
    change c ∈ P.asIdeal ↔ (τ t).symm (τ t c) ∈ P.asIdeal
    rw [RingEquiv.symm_apply_apply]
  have hinj := ev_injective R' T Γ' _ ev τ hτ j' ho' hpt hcov
  have hsurj := exists_ev_eq R' T Γ' _ ev τ hτ j' ho' hpt hcov
  have hr : ev.range = Γ'.btOrder ⊤ := by
    refine le_antisymm ?_ (Algebra.adjoin_le fun f hf => hsurj f hf)
    rintro _ ⟨c, rfl⟩
    refine Algebra.subset_adjoin fun t g _ => ⟨⊤, trivial, pullSec j' (τ t c), fun u hu => ?_⟩
    refine (ValEmb.valAt_pull j' (Γ'.pt u).left _ (hpt u) (τ t c)).trans ?_
    exact congrArg (algebraMap R' (FractionRing R')) (hτ t c u)
  exact ⟨(AlgEquiv.ofInjective ev hinj).trans (Subalgebra.equivOfEq _ _ hr), hev⟩
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
