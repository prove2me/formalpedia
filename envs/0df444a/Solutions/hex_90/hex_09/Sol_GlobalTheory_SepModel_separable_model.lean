-- Prove2me | solution 1 for GlobalTheory.SepModel.separable_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:39:02.144617+00:00
-- url     : https://prove2.me/submissions/2dfe4850-74ba-4c59-96b2-57d1a0a1ef7e

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
import Theorems.hex_d7.hex_5c.Thm_GlobalTheory_SepModel_exists_nat_integral
import Theorems.hex_d1.hex_dc.Thm_GlobalTheory_SepModel_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.SepModel
namespace GlobalTheory.SepModel
theorem _root_.solution (F : Type) [Field F] [NumberField F] (p : Polynomial F) (hp : p.Separable) :
    ∃ N : ℕ, 0 < N ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ N →
      ∃ q : Polynomial (cenOrder ℓ F), q.map ((cenOrder ℓ F).val : cenOrder ℓ F →+* ℚ_[ℓ] ⊗[ℚ] F) =
        p.map (Algebra.TensorProduct.includeRight : F →ₐ[ℚ] ℚ_[ℓ] ⊗[ℚ] F).toRingHom ∧ q.Separable := by
  classical
  obtain ⟨a, b, hab⟩ := hp
  obtain ⟨N, hN0, hN⟩ := exists_nat_integral (p.coeffs ∪ a.coeffs ∪ b.coeffs)
  have hcoef : ∀ r : Polynomial F, r.coeffs ⊆ p.coeffs ∪ a.coeffs ∪ b.coeffs →
      ∀ n, IsIntegral ℤ ((N : F) * r.coeff n) := by
    intro r hs n
    by_cases h0 : r.coeff n = 0
    · rw [h0, mul_zero]; exact isIntegral_zero
    · exact hN _ (hs (Polynomial.coeff_mem_coeffs h0))
  refine ⟨N, hN0, fun ℓ _ hℓ => ?_⟩
  obtain ⟨q, hq⟩ := exists_lift ℓ hℓ p (hcoef p (fun x hx => by simp [hx]))
  obtain ⟨a', ha'⟩ := exists_lift ℓ hℓ a (hcoef a (fun x hx => by simp [hx]))
  obtain ⟨b', hb'⟩ := exists_lift ℓ hℓ b (hcoef b (fun x hx => by simp [hx]))
  refine ⟨q, hq, a', b', ?_⟩
  apply Polynomial.map_injective ((cenOrder ℓ F).val : cenOrder ℓ F →+* ℚ_[ℓ] ⊗[ℚ] F) Subtype.val_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
    ha', hb', hq, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
    ← Polynomial.map_add, hab, Polynomial.map_one, Polynomial.map_one]
end GlobalTheory.SepModel
