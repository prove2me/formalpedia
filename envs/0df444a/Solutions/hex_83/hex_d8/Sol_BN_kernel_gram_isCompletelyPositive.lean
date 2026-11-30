-- Prove2me | solution 1 for BN.kernel_gram_isCompletelyPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:14:56.25305+00:00
-- url     : https://prove2.me/submissions/53c96793-34fe-4014-9e60-5e5b48f4d232

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Theorems.hex_ba.hex_e5.Thm_BN_kernel_lemma
import Theorems.hex_ee.hex_f2.Thm_BN_kernelCoeffN_nonneg
import Theorems.hex_71.hex_6c.Thm_BN_kernelCoeffP_nonneg
import Theorems.hex_76.hex_d6.Thm_BN_kernelCoeffZ_nonneg
import Theorems.hex_4f.hex_01.Thm_BN_kernel_gram_eq
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul
import Theorems.hex_06.hex_0a.Thm_BN_isCompletelyPositive_vecMulVec


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution {κ : Type*} [Fintype κ] [DecidableEq κ]
    (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i)
    (x : κ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    IsCompletelyPositive
      (fun j ℓ ↦ U t q γ (x j) ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ (x ℓ)) := by
  have hn : 0 ≤ fun j : κ ↦ N t q (x j) := fun j ↦
    (zero_le_one : (0 : ℝ) ≤ 1).trans
      (kernel_lemma t q γ hq hγ htmono htpos (hx j)).1
  have hp : 0 ≤ fun j : κ ↦ P t q (x j) := fun j ↦
    (kernel_lemma t q γ hq hγ htmono htpos (hx j)).2.1
  have hz : 0 ≤ fun j : κ ↦ Z t q γ (x j) := fun j ↦
    (kernel_lemma t q γ hq hγ htmono htpos (hx j)).2.2.1
  rw [kernel_gram_eq t q γ hq hγ x]
  exact
    (((isCompletelyPositive_vecMulVec hn).smul (kernelCoeffN_nonneg t q hq)).add
      ((isCompletelyPositive_vecMulVec hp).smul (kernelCoeffP_nonneg t q hq))).add
      ((isCompletelyPositive_vecMulVec hz).smul (kernelCoeffZ_nonneg t q γ hq hγ))
end BN
