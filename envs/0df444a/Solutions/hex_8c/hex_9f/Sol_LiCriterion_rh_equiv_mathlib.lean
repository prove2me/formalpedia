-- Prove2me | solution 1 for LiCriterion.rh_equiv_mathlib
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:11.194532+00:00
-- url     : https://prove2.me/submissions/c1c19882-5b5a-4ec8-b11d-e2454c92ccb8

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_1b.hex_19.Thm_LiCriterion_xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero
attribute [local simp] LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity



set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion
namespace LiCriterion
theorem _root_.solution :
    RiemannHypothesis ↔
      (∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1 / 2) := by
  constructor
  · intro hRH s hs hstrip
    have hnot_trivial : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have htriv_re : ((-2 * ((n + 1 : ℂ))).re : ℝ) = -2 * (n + 1) := by
        norm_num
      rw [htriv_re] at hstrip
      linarith
    have hs_ne_one : s ≠ 1 := by
      intro hs1
      have : (1 : ℝ) < 1 := by simpa [hs1] using hstrip.2
      linarith
    exact hRH s hs hnot_trivial hs_ne_one
  · intro hstrip s hs hnot_trivial hs_ne_one
    have hs_lt_one : s.re < 1 := by
      by_contra hs_ge_one
      push Not at hs_ge_one
      exact (riemannZeta_ne_zero_of_one_le_re hs_ge_one) hs
    have hs_pos : 0 < s.re := by
      by_contra hs_nonpos
      push Not at hs_nonpos
      have hs_ne_zero : s ≠ 0 := by
        intro hs0
        rw [hs0, riemannZeta_zero] at hs
        norm_num at hs
      have hGammaR_ne : Gammaℝ s ≠ 0 := by
        intro hGammaR
        rcases Gammaℝ_eq_zero_iff.mp hGammaR with ⟨n, hn⟩
        cases n with
        | zero =>
            exact hs_ne_zero (by simpa using hn)
        | succ n =>
            exact hnot_trivial ⟨n, by
              simpa [Nat.succ_eq_add_one, mul_assoc, mul_left_comm, mul_comm] using hn⟩
      have hCompleted : completedRiemannZeta s = 0 := by
        rw [riemannZeta_def_of_ne_zero hs_ne_zero] at hs
        exact (div_eq_zero_iff.mp hs).resolve_right hGammaR_ne
      have h1ms_ge_one : 1 ≤ (1 - s).re := by
        simp only [sub_re, one_re]
        linarith
      have h1ms_ne_zero : 1 - s ≠ 0 := by
        intro hzero
        exact hs_ne_one (sub_eq_zero.mp hzero).symm
      have hCompleted' : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]
        exact hCompleted
      have h1ms_zero : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero h1ms_ne_zero, hCompleted', zero_div]
      exact (riemannZeta_ne_zero_of_one_le_re h1ms_ge_one) h1ms_zero
    exact hstrip s hs ⟨hs_pos, hs_lt_one⟩
end LiCriterion
