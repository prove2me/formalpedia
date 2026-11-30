-- Prove2me | solution 1 for GlobalTheory.CmIdealGlue.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:10:42.714344+00:00
-- url     : https://prove2.me/submissions/ef2cb5eb-8d0f-46e5-85b4-6e838f614d85

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
import Theorems.hex_9e.hex_1d.Thm_GlobalTheory_CmIdealGlue_natCast_tmul
import Theorems.hex_cd.hex_ef.Thm_GlobalTheory_CmIdealGlue_natCast_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]
namespace GlobalTheory.CmIdealGlue
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) (x : ℤ_[ℓ] ⊗[ℤ] Λ) :
    ∃ a : Λ, ∃ r : ℤ_[ℓ] ⊗[ℤ] Λ, x = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] a + ((ℓ : ℤ_[ℓ] ⊗[ℤ] Λ) ^ k) * r := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul z b =>
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k z)
    refine ⟨(PadicInt.appr z k : Λ) * b, w ⊗ₜ[ℤ] b, ?_⟩
    have hz : z = (PadicInt.appr z k : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ k * w := by rw [mul_comm, hw]; ring
    conv_lhs => rw [hz]
    have hl : ((ℓ : ℤ_[ℓ] ⊗[ℤ] Λ)) ^ k = ((ℓ : ℤ_[ℓ]) ^ k) ⊗ₜ[ℤ] (1 : Λ) := by
      rw [natCast_eq, Algebra.TensorProduct.tmul_pow, one_pow]
    rw [TensorProduct.add_tmul, natCast_tmul, hl, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy =>
    obtain ⟨a, r, rfl⟩ := hx
    obtain ⟨a', r', rfl⟩ := hy
    exact ⟨a + a', r + r', by rw [TensorProduct.tmul_add]; ring⟩
end GlobalTheory.CmIdealGlue
