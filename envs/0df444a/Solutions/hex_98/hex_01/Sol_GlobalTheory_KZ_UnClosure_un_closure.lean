-- Prove2me | solution 1 for GlobalTheory.KZ.UnClosure.un_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:09.886736+00:00
-- url     : https://prove2.me/submissions/220912d8-d491-4cd1-b836-c2b90bccde77

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Theorems.hex_83.hex_2d.Thm_GlobalTheory_KZ_UnClosure_one_mem
import Theorems.hex_0e.hex_d0.Thm_GlobalTheory_KZ_UnClosure_mul_mem
import Theorems.hex_92.hex_56.Thm_GlobalTheory_KZ_UnClosure_inv_mem
import Theorems.hex_8e.hex_be.Thm_GlobalTheory_KZ_UnClosure_pow_mem_self
import Theorems.hex_b4.hex_bd.Thm_GlobalTheory_KZ_UnClosure_mem_of_mem_mul
import Theorems.hex_4f.hex_92.Thm_GlobalTheory_KZ_UnClosure_pow_mem
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_KZ_UnClosure_mem_of_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnClosure
namespace GlobalTheory.KZ.UnClosure
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε),
    Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) →
    ∀ (m : ℕ), 1 ∈ X.Un m ∧ (∀ f g, f ∈ X.Un m → g ∈ X.Un m → f * g ∈ X.Un m) ∧ (∀ f, f ∈ X.Un m → f⁻¹ ∈ X.Un m) ∧
      (∀ g : X.Kˣ, g ^ m ∈ X.Un m) ∧ (∀ (k : ℕ) f, f ∈ X.Un (m * k) → f ∈ X.Un m) ∧
      (∀ (k : ℕ) f, f ∈ X.Un m → f ^ k ∈ X.Un m) ∧
      ∀ (k : ℕ) (g : X.Kˣ), 0 < m → g ^ m ∈ X.Un (m * k) → g ∈ X.Un k := by
  intro Ω _ _ _ ε X _ _ m
  exact ⟨one_mem X m, mul_mem X m, inv_mem X m, pow_mem_self X m, fun k f hf => mem_of_mem_mul X m k f hf,
    fun k f hf => pow_mem X m k f hf, fun k g hm hg => mem_of_pow_mem X m k g hm hg⟩
end GlobalTheory.KZ.UnClosure
