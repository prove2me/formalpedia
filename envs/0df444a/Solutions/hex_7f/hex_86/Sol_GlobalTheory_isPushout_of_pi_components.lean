-- Prove2me | solution 1 for GlobalTheory.isPushout_of_pi_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T23:16:09.377296+00:00
-- url     : https://prove2.me/submissions/63032823-5901-4d49-9df5-b3f3a25a2676

import Mathlib
import Definitions.hex_d6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomIsPushoutOfPiComponents
import Theorems.hex_b9.hex_a1.Thm_GlobalTheory_isPushout_of_pi_components_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {A P A' P' : Type} [CommRing A] [CommRing P] [CommRing A'] [CommRing P'] {n : ℕ}
    {Pi P'i : Fin n → Type} [∀ i, CommRing (Pi i)] [∀ i, CommRing (P'i i)]
    (f : A →+* P) (k : A →+* A') (k' : P →+* P') (h' : A' →+* P')
    (g : ∀ i, P →+* Pi i) (g' : ∀ i, P' →+* P'i i) (kk : ∀ i, Pi i →+* P'i i) (hh : ∀ i, A' →+* P'i i),
    Function.Bijective (fun (x : P) (i : Fin n) => g i x) →
    Function.Bijective (fun (x : P') (i : Fin n) => g' i x) →
    (∀ i, (g' i).comp k' = (kk i).comp (g i)) → (∀ i, (g' i).comp h' = hh i) →
    (∀ i, CategoryTheory.IsPushout (CommRingCat.ofHom ((g i).comp f)) (CommRingCat.ofHom k)
      (CommRingCat.ofHom (kk i)) (CommRingCat.ofHom (hh i))) →
    CategoryTheory.IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom k) (CommRingCat.ofHom k')
      (CommRingCat.ofHom h') := by
  intro A P A' P' _ _ _ _ n Q Q' _ _ f k k' h' g g' kk hh hg hg' hk hh' H
  have hw : ∀ i a, kk i (g i (f a)) = hh i (k a) := fun i a =>
    congrArg (fun φ : CommRingCat.of A ⟶ CommRingCat.of (Q' i) => φ.hom a) (H i).w
  have hk1 : ∀ i x, g' i (k' x) = kk i (g i x) := fun i x => RingHom.congr_fun (hk i) x
  have hh1 : ∀ i x, g' i (h' x) = hh i x := fun i x => RingHom.congr_fun (hh' i) x
  have hc : ∀ a, k' (f a) = h' (k a) := fun a => hg'.1 (funext fun i => by
    show g' i (k' (f a)) = g' i (h' (k a))
    rw [hk1, hh1, hw])
  letI : Algebra A P := f.toAlgebra
  letI : Algebra A A' := k.toAlgebra
  letI : Algebra P P' := k'.toAlgebra
  letI : Algebra A' P' := h'.toAlgebra
  letI : Algebra A P' := (k'.comp f).toAlgebra
  haveI : IsScalarTower A P P' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A A' P' := IsScalarTower.of_algebraMap_eq fun a => hc a
  letI : ∀ i, Algebra A (Q i) := fun i => ((g i).comp f).toAlgebra
  letI : ∀ i, Algebra (Q i) (Q' i) := fun i => (kk i).toAlgebra
  letI : ∀ i, Algebra A' (Q' i) := fun i => (hh i).toAlgebra
  letI : ∀ i, Algebra A (Q' i) := fun i => ((kk i).comp ((g i).comp f)).toAlgebra
  haveI : ∀ i, IsScalarTower A (Q i) (Q' i) := fun i => IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : ∀ i, IsScalarTower A A' (Q' i) := fun i => IsScalarTower.of_algebraMap_eq fun a => hw i a
  have H' : ∀ i, Algebra.IsPushout A A' (Q i) (Q' i) := fun i =>
    (CommRingCat.isPushout_iff_isPushout.mp (H i)).symm
  have := isPushout_of_pi_components_alg (A := A) (P := P) (A' := A') (P' := P') (Q := Q) (Q' := Q')
    (fun i => { g i with commutes' := fun _ => rfl })
    (fun i => { g' i with commutes' := fun a => hh1 i a }) hg hg' hk1 H'
  exact CommRingCat.isPushout_iff_isPushout.mpr this.symm
end GlobalTheory
