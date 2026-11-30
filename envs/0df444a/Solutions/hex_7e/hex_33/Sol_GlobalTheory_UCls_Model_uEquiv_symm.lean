-- Prove2me | solution 1 for GlobalTheory.UCls.Model.uEquiv_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:22.995744+00:00
-- url     : https://prove2.me/submissions/cd30317a-c0f8-4994-b74c-871ac5b8cbfe

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_UCls_Model_isUA_inv
import Theorems.hex_63.hex_2b.Thm_GlobalTheory_UCls_Model_isKM_inv
import Theorems.hex_fc.hex_86.Thm_GlobalTheory_UCls_Model_ratM_mul
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_UCls_Model_ratM_one
import Theorems.hex_92.hex_fb.Thm_GlobalTheory_UCls_Model_one_tmul_injective
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_UCls_Model_ratM_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)
namespace GlobalTheory.UCls.Model
theorem _root_.solution {a b : Matrix (Fin n) (Fin n) (RA F E)} (h : UEquiv c G L M a b) : UEquiv c G L M b a := by
  obtain ⟨γ, hγ, k, hk, rfl⟩ := h
  have hd : IsUnit γ.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have h1 := hγ.1
    rw [ratM_det, h0, TensorProduct.tmul_zero, isUnit_zero_iff] at h1
    exact zero_ne_one (α := E) (one_tmul_injective (F := F) (by simpa [Algebra.TensorProduct.one_def] using h1))
  have hi : ratM F γ⁻¹ * ratM F γ = 1 := by rw [← ratM_mul, nonsing_inv_mul γ hd, ratM_one]
  refine ⟨γ⁻¹, by rw [← inv_eq_left_inv hi]; exact isUA_inv c G hγ, k⁻¹, isKM_inv c G L M hk, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv k hk.1.1, Matrix.mul_one, ← Matrix.mul_assoc, hi,
    Matrix.one_mul]
end GlobalTheory.UCls.Model
