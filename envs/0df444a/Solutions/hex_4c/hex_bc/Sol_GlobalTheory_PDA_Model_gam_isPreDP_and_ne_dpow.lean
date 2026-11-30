-- Prove2me | solution 1 for GlobalTheory.PDA.Model.gam_isPreDP_and_ne_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:43.708324+00:00
-- url     : https://prove2.me/submissions/007aafbb-cf48-44b4-87ce-2e4d21dbd395

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Theorems.hex_5c.hex_9d.Thm_GlobalTheory_PDA_Model_mem_two
import Theorems.hex_56.hex_11.Thm_GlobalTheory_PDA_Model_gam_mul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution : IsPreDP (Ideal.span {(2 : ZMod 4)}) gam ∧
    ∀ δ : DividedPowers (Ideal.span {(2 : ZMod 4)}), δ.dpow ≠ gam := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun δ h ↦ ?_⟩
  · intro n x hx; rw [mem_two] at hx; simp only [gam, hx, if_false]
  · intro x hx; rw [mem_two] at hx; simp [gam, hx]
  · intro x hx; rw [mem_two] at hx; simp [gam, hx]
  · intro n hn x hx; rw [mem_two] at hx ⊢; simp only [gam, hx, hn, if_true, if_false]; split_ifs <;> simp [hx]
  · intro n x hx y hy
    rw [mem_two] at hx hy
    rcases n with _ | n
    · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      revert x y; decide
    · rw [Finset.Nat.sum_antidiagonal_succ]
      rcases n with _ | n
      · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        revert x y; decide
      · rw [Finset.Nat.sum_antidiagonal_succ', Finset.sum_eq_zero fun k _ ↦ gam_mul _ _ (by omega) (by omega) _ _]
        simp only [gam, add_zero]
        by_cases h : n + 1 + 1 = 1 ∨ n + 1 + 1 = 4 <;> simp only [h] <;> simp <;> revert x y <;> decide
  · intro n a x hx
    rw [mem_two] at hx
    by_cases h0 : n = 0
    · subst h0; revert a x; decide
    by_cases h1 : n = 1
    · subst h1; revert a x; decide
    by_cases h4 : n = 4
    · subst h4; revert a x; decide
    simp [gam, h0, h1, h4]
  · intro m n x hx
    rw [mem_two] at hx
    by_cases hm : m = 0
    · subst hm; simp [gam, hx]
    by_cases hn : n = 0
    · subst hn; simp [gam, hx]
    rw [gam_mul m n hm hn]
    by_cases h4 : m + n = 4
    · have : m = 1 ∧ n = 3 ∨ m = 2 ∧ n = 2 ∨ m = 3 ∧ n = 1 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert x <;> decide
    · have h1 : m + n ≠ 1 := by omega
      have h0 : m + n ≠ 0 := by omega
      simp only [gam, h0, h1, h4]; simp
  · have := δ.dpow_comp (m := 2) (n := 2) (x := 2) (by omega) ((mem_two 2).2 (Or.inr rfl))
    rw [h] at this
    have hb : Nat.uniformBell 2 2 = 3 := by
      have := Nat.uniformBell_mul_eq 2 (n := 2) (by omega)
      simp [Nat.factorial] at this; omega
    rw [hb] at this
    revert this; decide
end GlobalTheory.PDA.Model
