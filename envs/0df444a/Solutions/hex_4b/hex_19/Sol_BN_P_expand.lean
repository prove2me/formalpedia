-- Prove2me | solution 1 for BN.P_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:24:30.713603+00:00
-- url     : https://prove2.me/submissions/3157e554-cfe5-4f5a-a49d-451b966eb20b

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Theorems.hex_53.hex_e0.Thm_BN_sum_add_swap_lt
import Theorems.hex_d2.hex_85.Thm_BN_m_one
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
namespace BN
theorem _root_.solution (x : ℝ) :
    P t q x =
      a0 t q * x +
        ∑ i, q i * t i * (x ^ 2 - truncSq (t i) x) +
          ∑ i, ∑ j ∈ univ.filter (fun j ↦ i < j),
            q i * q j * (t j - t i) *
              (truncSq (t i) x - truncSq (t j) x) := by
  set a : Fin k → ℝ := fun i ↦ truncSq (t i) x
  have hlin : m t q 1 * x ^ 2 - h1 t q x = ∑ i, q i * t i * (x ^ 2 - a i) := by
    simp only [m_one, h1, mul_sub]
    rw [sum_mul, ← sum_sub_distrib]
  have hcross :
      m t q 1 * h t q x - m t q 0 * h1 t q x =
        ∑ i, ∑ j, q i * q j * (t i - t j) * a j := by
    simp only [m, h, h1, pow_one, pow_zero, mul_one]
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hpairs :
      ∑ i, ∑ j, q i * q j * (t i - t j) * a j =
        ∑ i, ∑ j ∈ univ.filter (fun j ↦ i < j),
          q i * q j * (t j - t i) * (a i - a j) := by
    let f : Fin k → Fin k → ℝ := fun i j ↦ q i * q j * (t i - t j) * a j
    have hf : ∀ i, f i i = 0 := by intro i; simp [f]
    have hfi : ∀ i j, f i j + f j i = q i * q j * (t j - t i) * (a i - a j) := by
      intro i j
      simp only [f]
      ring
    simpa [f, hfi] using sum_add_swap_lt (k := k) f hf
  have hP :
      P t q x =
        a0 t q * x + (m t q 1 * x ^ 2 - h1 t q x) +
          (m t q 1 * h t q x - m t q 0 * h1 t q x) := by
    simp only [P, a0]
    ring
  simp only [hP, hlin, hcross, hpairs, a]
end BN
