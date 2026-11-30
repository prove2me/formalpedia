-- Prove2me | solution 1 for BN.kernel_lemma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:06:07.250124+00:00
-- url     : https://prove2.me/submissions/4c470bf6-cf5e-4144-b849-3ac3c945c769

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Theorems.hex_ae.hex_1f.Thm_BN_N_ge_one
import Theorems.hex_55.hex_22.Thm_BN_P_nonneg
import Theorems.hex_4c.hex_c7.Thm_BN_Z_nonneg
import Theorems.hex_08.hex_10.Thm_P2M_BN___factor_0f5870720006


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ N t q x ∧ 0 ≤ P t q x ∧ 0 ≤ Z t q γ x ∧
      ∀ y : ℝ,
        U t q γ x ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ y =
          N t q x * N t q y / (Δ t q * D2 t q) +
            2 * P t q x * P t q y / (a0 t q * D2 t q) +
              Z t q γ x * Z t q γ y / (γ * a0 t q * (γ + a0 t q)) :=
  ⟨N_ge_one t q x hq hx htmono htpos,
    P_nonneg t q hq htpos htmono hx,
    Z_nonneg t q γ hq hγ hx,
    fun y ↦ 𝒦_factor t q γ hq hγ x y⟩
end BN
