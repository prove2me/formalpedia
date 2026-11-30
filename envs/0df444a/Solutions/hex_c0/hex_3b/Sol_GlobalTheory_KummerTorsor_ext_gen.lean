-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.ext_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:15.825574+00:00
-- url     : https://prove2.me/submissions/310efb68-82e3-4ef4-9599-6d388567f3dd

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_d2.hex_73.Thm_GlobalTheory_KummerTorsor_one_tmul_algebraMap
import Theorems.hex_c9.hex_1a.Thm_GlobalTheory_KummerTorsor_algebraMap_tmul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
namespace GlobalTheory.KummerTorsor
theorem _root_.solution (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1)))
    (X : Alg φ ⊗[B] Alg φ)
    (hX : ∀ ℓ, X * ((1 : Alg φ) ⊗ₜ[B] gen φ ℓ) = X * (act φ ζ hζ g (gen φ ℓ) ⊗ₜ[B] (1 : Alg φ)))
    (b : Alg φ) : X * ((1 : Alg φ) ⊗ₜ[B] b) = X * (act φ ζ hζ g b ⊗ₜ[B] (1 : Alg φ)) := by
  have hm : ∀ a d : Alg φ, (a * d) ⊗ₜ[B] (1 : Alg φ) = (a ⊗ₜ[B] (1 : Alg φ)) * (d ⊗ₜ[B] 1) := by
    intro a d; rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have h1 : ∀ a d : Alg φ, (1 : Alg φ) ⊗ₜ[B] (a * d) = ((1 : Alg φ) ⊗ₜ[B] a) * (1 ⊗ₜ[B] d) := by
    intro a d; rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction p using MvPolynomial.induction_on
  next r =>
    rw [← algebraMap_eq_mk, AlgEquiv.commutes, one_tmul_algebraMap, algebraMap_tmul_one]
  next p p' hp hp' =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, mul_add, hp, hp']
  next p ℓ hp =>
    have : Ideal.Quotient.mk (ideal φ) (p * MvPolynomial.X ℓ) =
        Ideal.Quotient.mk (ideal φ) p * gen φ ℓ := by rw [map_mul]; rfl
    rw [this, map_mul, hm, h1]
    calc X * (((1 : Alg φ) ⊗ₜ[B] Ideal.Quotient.mk (ideal φ) p) * (1 ⊗ₜ[B] gen φ ℓ))
        = (X * ((1 : Alg φ) ⊗ₜ[B] Ideal.Quotient.mk (ideal φ) p)) * (1 ⊗ₜ[B] gen φ ℓ) :=
          (mul_assoc _ _ _).symm
      _ = (X * (act φ ζ hζ g (Ideal.Quotient.mk (ideal φ) p) ⊗ₜ[B] (1 : Alg φ))) *
            (1 ⊗ₜ[B] gen φ ℓ) := by rw [hp]
      _ = (act φ ζ hζ g (Ideal.Quotient.mk (ideal φ) p) ⊗ₜ[B] (1 : Alg φ)) *
            (X * (1 ⊗ₜ[B] gen φ ℓ)) := by ring
      _ = (act φ ζ hζ g (Ideal.Quotient.mk (ideal φ) p) ⊗ₜ[B] (1 : Alg φ)) *
            (X * (act φ ζ hζ g (gen φ ℓ) ⊗ₜ[B] (1 : Alg φ))) := by rw [hX]
      _ = _ := by ring
end GlobalTheory.KummerTorsor
