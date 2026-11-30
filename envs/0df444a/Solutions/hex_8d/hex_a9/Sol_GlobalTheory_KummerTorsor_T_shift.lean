-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.T_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:17.935819+00:00
-- url     : https://prove2.me/submissions/7ae366ca-4c73-4be9-b273-6d2d39bd1289

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective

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
theorem _root_.solution
    (hsw : ∀ e ℓ : L, (gen φ e ⊗ₜ[B] gen φ ℓ : Alg φ ⊗[B] Alg φ) = gen φ ℓ ⊗ₜ gen φ e)
    (c : L →₀ B) (ℓ : L) (j : ℕ) (hj : j ≤ n) :
    T φ c j * ((1 : Alg φ) ⊗ₜ[B] gen φ ℓ) = T φ c (j + 1) * (gen φ ℓ ⊗ₜ[B] (1 : Alg φ)) := by
  simp only [T, Finsupp.sum, Finset.sum_mul, smul_mul_assoc]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  have h1 : n + 1 - j = (n - j) + 1 := by omega
  have h2 : n + 1 - (j + 1) = n - j := by omega
  calc (gen φ f ^ (n + 1 - j)) ⊗ₜ[B] (gen φ f ^ j) * ((1 : Alg φ) ⊗ₜ[B] gen φ ℓ)
      = ((gen φ f ^ (n - j)) ⊗ₜ[B] (gen φ f ^ j)) * (gen φ f ⊗ₜ[B] gen φ ℓ) := by
        rw [h1, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          pow_succ, mul_one]
    _ = ((gen φ f ^ (n - j)) ⊗ₜ[B] (gen φ f ^ j)) * (gen φ ℓ ⊗ₜ[B] gen φ f) := by rw [hsw]
    _ = _ := by
        rw [h2, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          pow_succ, mul_one]
end GlobalTheory.KummerTorsor
