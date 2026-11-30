-- Prove2me | solution 1 for P2M_UpperTheory_V_abelian__algHom_ext_89c6a265d96c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:31.274765+00:00
-- url     : https://prove2.me/submissions/b99a5f10-be17-45ce-8185-75cc32c86a6a

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]
namespace UpperTheory.V.abelian₂
theorem _root_.solution (I : Ideal R) [IsHausdorff I R] {φ ψ : O⟦X⟧ →ₐ[O] R} (hI : φ X ∈ I)
    (h : φ X = ψ X) : φ = ψ := by
  refine AlgHom.ext fun f => eq_of_sub_mem_pow I fun n => ?_
  obtain ⟨g, hg⟩ : (X : O⟦X⟧) ^ n ∣ f - (trunc n f : O⟦X⟧) :=
    X_pow_dvd_iff.2 fun i hi => by simp [coeff_trunc, hi]
  have hp : φ (trunc n f : O⟦X⟧) = ψ (trunc n f : O⟦X⟧) := by
    have : φ.comp (Polynomial.coeToPowerSeries.algHom O) = ψ.comp (Polynomial.coeToPowerSeries.algHom O) :=
      Polynomial.algHom_ext (by simpa using h)
    simpa using DFunLike.congr_fun this (trunc n f)
  have : φ f - ψ f = φ X ^ n * (φ g - ψ g) := by
    rw [sub_eq_iff_eq_add.1 hg]
    simp only [map_add, map_mul, map_pow, hp, h]
    ring
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hI n)
end UpperTheory.V.abelian₂
