-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspDecay.coeff_and_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:56:10.090066+00:00
-- url     : https://prove2.me/submissions/d7b8d7ef-1ce5-4da4-ac59-b25d847d9a41

import Mathlib
import Definitions.hex_76.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBoundOfIsBigO
import Theorems.hex_23.hex_03.Thm_GlobalTheory_CompanionTheory_CuspDecay_exists_bound_of_isBigO
import Theorems.hex_41.hex_6e.Thm_GlobalTheory_CompanionTheory_CuspDecay_exists_exp_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Asymptotics CongruenceSubgroup ModularFormClass
open scoped Real MatrixGroups Modular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspDecay
namespace GlobalTheory.CompanionTheory.CuspDecay
theorem _root_.solution {N : ℕ} [NeZero N] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [CuspFormClass F (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (a : ℕ → ℂ)
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ)) (f τ)) :
    a 0 = 0 ∧ (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2)) ∧
      ∃ D : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → ‖f τ‖ ≤ D * Real.exp (-τ.im) := by
  have hΓ : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  have hcoef : ∀ m, a m = (qExpansion 1 f).coeff m := by
    refine ModularFormClass.qExpansion_coeff_unique (Γ := (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
      (k := k) one_pos hΓ fun τ ↦ ?_
    convert ha τ using 3 with n
    rw [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoef]
    exact CuspFormClass.qExpansion_coeff_zero (Γ := (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
      (k := k) f one_pos hΓ
  · have h := CuspFormClass.qExpansion_isBigO (Γ := (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
      (k := k) f
    have hw : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty = 1 := by simp
    rw [hw] at h
    have ha' : a = fun n ↦ (qExpansion 1 f).coeff n := funext hcoef
    rw [← ha'] at h
    exact exists_bound_of_isBigO h
  · obtain ⟨C, hC⟩ := CuspFormClass.exists_bound (Γ := (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
      (k := k) f
    have hO := CuspFormClass.exp_decay_atImInfty (Γ := (Gamma1 N : Subgroup (GL (Fin 2) ℝ)))
      (k := k) (h := 1) f one_pos hΓ
    simp only [Nat.cast_one, div_one] at hO
    exact exists_exp_bound (by simpa using hO) hC
end GlobalTheory.CompanionTheory.CuspDecay
