-- Prove2me | solution 1 for GlobalTheory.comap_map_eq_maximalIdeal_of_finite_formallyUnramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:38:07.276245+00:00
-- url     : https://prove2.me/submissions/a0380d41-cfe2-4a8b-96f7-c4d7b15085ef

import Mathlib
import Definitions.hex_0b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {B R : Type} [CommRing B] [CommRing R]
    (ψ : B →+* R) (hf : ψ.Finite) (hu : ψ.FormallyUnramified) (Q : Ideal R) [Q.IsPrime] :
    (Q.comap ψ).map ((algebraMap R (Localization.AtPrime Q)).comp ψ) =
      maximalIdeal (Localization.AtPrime Q) := by
  algebraize [ψ]
  haveI hQ' : (Q.comap ψ).IsPrime := Ideal.comap_isPrime ψ Q
  letI : Algebra (Localization.AtPrime (Q.comap ψ)) (Localization.AtPrime Q) :=
    (Localization.localRingHom (Q.comap ψ) Q ψ rfl).toAlgebra
  have hcomp : (algebraMap (Localization.AtPrime (Q.comap ψ)) (Localization.AtPrime Q)).comp
      (algebraMap B (Localization.AtPrime (Q.comap ψ))) = (algebraMap R (Localization.AtPrime Q)).comp ψ := by
    ext b
    simp [RingHom.algebraMap_toAlgebra, Localization.localRingHom_to_map]
  haveI : IsScalarTower B (Localization.AtPrime (Q.comap ψ)) (Localization.AtPrime Q) :=
    IsScalarTower.of_algebraMap_eq (fun b => (RingHom.congr_fun hcomp b).symm)
  haveI : Algebra.FormallyUnramified B R := hu
  haveI : Algebra.FormallyUnramified B (Localization.AtPrime Q) := Algebra.FormallyUnramified.comp B R _
  haveI : Algebra.FormallyUnramified (Localization.AtPrime (Q.comap ψ)) (Localization.AtPrime Q) :=
    .of_restrictScalars B _ _
  haveI : Module.Finite B R := hf
  haveI : Algebra.EssFiniteType B (Localization.AtPrime Q) := .comp B R _
  haveI : Algebra.EssFiniteType (Localization.AtPrime (Q.comap ψ)) (Localization.AtPrime Q) := .of_comp B _ _
  haveI : IsLocalHom (algebraMap (Localization.AtPrime (Q.comap ψ)) (Localization.AtPrime Q)) := by
    rw [RingHom.algebraMap_toAlgebra]; infer_instance
  have h := Algebra.FormallyUnramified.map_maximalIdeal (R := Localization.AtPrime (Q.comap ψ))
    (S := Localization.AtPrime Q)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp] at h
  exact h
end GlobalTheory
