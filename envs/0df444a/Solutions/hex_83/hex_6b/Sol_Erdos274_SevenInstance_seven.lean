-- Prove2me | solution 1 for Erdos274.SevenInstance.seven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:11:18.993735+00:00
-- url     : https://prove2.me/submissions/87c8a77d-7143-407b-be1a-6769d5ff57dc

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Theorems.hex_46.hex_df.Thm_Erdos274_SevenInstance_orderOf_two
public import Theorems.hex_60.hex_e9.Thm_Erdos274_SevenInstance_orderOf_three
public import Theorems.hex_a9.hex_9a.Thm_Erdos274_SevenInstance_orderOf_five
public import Theorems.hex_e2.hex_45.Thm_Erdos274_SevenInstance_q_prime
public import Theorems.hex_89.hex_f1.Thm_Erdos274_SevenInstance_PiN_real
public import Theorems.hex_61.hex_49.Thm_Erdos274_SevenInstance_ratioN_real
public import Theorems.hex_b2.hex_7c.Thm_Erdos274_ApexCharging_w_single
public import Theorems.hex_95.hex_75.Thm_Erdos274_DivisorWeight_W_univ_ratio
public import Theorems.hex_2e.hex_e9.Thm_Erdos274_DivisorWeight_ratio_ne_top
public import Theorems.hex_90.hex_9d.Thm_Erdos274_DivisorWeight_ratio_ne_zero
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_f6.hex_af.Thm_Erdos274_SevenClosure_closure_ineq
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal
namespace Erdos274.SevenInstance
theorem _root_.solution {κ : Type*} {t t₃ t₅ : ℕ}
    (ht : t = orderOf (2 : ZMod 7)) (ht₃ : t₃ = orderOf (3 : ZMod 7))
    (ht₅ : t₅ = orderOf (5 : ZMod 7))
    {H₀ A B : Finset (Fin 4 → ℕ)} (hH₀ : IsAntichain (· ≤ ·) (H₀ : Set (Fin 4 → ℕ)))
    (hne : H₀.Nonempty)
    {J J₇₈ : Finset κ} (hJ : J₇₈ ⊆ J) (hd l : κ → Fin 4 → ℕ)
    (hhd : ∀ p ∈ J, hd p ∈ up (H₀ : Set (Fin 4 → ℕ)))
    (hCB : ∀ p ∈ J, Pi.single 3 1 ≤ l p ∨ Pi.single 0 t ≤ l p ∨
      ∃ f ∈ ({Pi.single 1 t₃, Pi.single 2 t₅} : Finset (Fin 4 → ℕ)), f ≤ l p)
    (h78 : ∀ p ∈ J₇₈, Pi.single 3 1 ≤ l p ∨ Pi.single 0 t ≤ l p)
    (hinj : Set.InjOn (fun p ↦ hd p + l p) J)
    (hA : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single 3 1 → hd p ∈ A)
    (hB : ∀ p ∈ J, hd p ∈ H₀ → l p = Pi.single 0 t → hd p ∈ B)
    (ν a₇ a₈ : ℝ≥0∞)
    (hν : ν ≤ ∑ p ∈ J, w (ratio q) (hd p + l p))
    (ha : a₇ + a₈ ≤ ∑ p ∈ J₇₈, w (ratio q) (hd p + l p))
    (hLO : W (ratio q) (up (H₀ : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * ν)
    (hLOA : W (ratio q) (up (A : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * a₇)
    (hLOB : W (ratio q) (up (B : Set (Fin 4 → ℕ))) ≤ W (ratio q) univ * a₈) : False := by
  rw [orderOf_two] at ht
  rw [orderOf_three] at ht₃
  rw [orderOf_five] at ht₅
  subst ht ht₃ ht₅
  have hWu : W (ratio q) univ = (PiN q : ℝ≥0∞) := W_univ_ratio q_prime
  have hPm : W (ratio q) univ ≠ ⊤ := by rw [hWu]; exact ENNReal.coe_ne_top
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  have hγ1 : ∑ m ∈ Finset.Ico 1 3, ratio q 0 ^ m ≤ 1 := by
    rw [hIco, Finset.sum_pair (by norm_num), ratio, ← ENNReal.coe_pow, ← ENNReal.coe_pow,
      ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast [ratioN_real]
    norm_num [q]
  have hγ : ratio q 0 ^ 3 ≤
      ratio q 3 * ratio q 0 ^ 3 + ratio q 3 * ∑ m ∈ Finset.Ico 1 3, ratio q 0 ^ m := by
    rw [hIco, Finset.sum_pair (by norm_num)]
    simp only [ratio, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_add,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast [ratioN_real]
    have hq0 : q 0 = 2 := rfl
    have hq3 : q 3 = 7 := rfl
    simp only [hq0, hq3]
    norm_num
  have hmain := closure_ineq (r := ratio q) ratio_ne_top (ratio_ne_zero q_prime) hPm (i := 0)
    (j := 3) (by decide) (t := 3) (by norm_num) ({Pi.single 1 6, Pi.single 2 6}) hH₀ hne hJ
    hd l hhd hCB h78 hinj hA hB ν a₇ a₈ hν ha hLO hLOA hLOB hγ1 hγ
  have hF : ∑ f ∈ ({Pi.single 1 6, Pi.single 2 6} : Finset (Fin 4 → ℕ)), w (ratio q) f
      = ratio q 1 ^ 6 + ratio q 2 ^ 6 := by
    rw [Finset.sum_pair (fun h ↦ by simpa using congrFun h 1), w_single, w_single]
  rw [hF, hWu] at hmain
  simp only [ratio, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_one,
    ← ENNReal.coe_ofNat, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hmain
  push_cast [ratioN_real, PiN_real] at hmain
  have hq0 : q 0 = 2 := rfl
  have hq1 : q 1 = 3 := rfl
  have hq2 : q 2 = 5 := rfl
  have hq3 : q 3 = 7 := rfl
  simp only [hq0, hq1, hq2, hq3] at hmain
  norm_num at hmain
end Erdos274.SevenInstance
