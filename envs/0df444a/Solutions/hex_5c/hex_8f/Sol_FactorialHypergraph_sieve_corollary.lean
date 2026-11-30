-- Prove2me | solution 1 for FactorialHypergraph.sieve_corollary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:26.387275+00:00
-- url     : https://prove2.me/submissions/da7e048b-0033-46eb-91d4-6d54d11d473c

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : AnalyticInputs) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 / 2 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ((smallCofactorSet α₀ L).card : ℝ) ≤ (L : ℝ) / 500 := by
  obtain ⟨C₀, hC₀, L₀, hL₀⟩ := h.smallCofactorSieve
  have hC₀pos : (0 : ℝ) < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hhalf : 1 / (1000 * C₀) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  refine ⟨1 / (1000 * C₀), by positivity, hhalf, ?_⟩
  classical
  set α₀ : ℝ := 1 / (1000 * C₀) with hα₀
  have hα₀pos : 0 < α₀ := by rw [hα₀]; positivity
  have hα₀small : α₀ ≤ 1 / 1000 := by
    rw [hα₀]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  refine ⟨max L₀ (max ⌈Real.exp (2000 * C₀)⌉₊ ⌈(200000 * C₀) ^ (4 : ℕ)⌉₊), ?_⟩
  intro L hL
  have hLL₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : ⌈Real.exp (2000 * C₀)⌉₊ ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL2 : ⌈(200000 * C₀) ^ (4 : ℕ)⌉₊ ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  -- basic size facts about `L`
  have hexp : Real.exp (2000 * C₀) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hL1)
  have hpow : ((200000 * C₀) ^ (4 : ℕ) : ℝ) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hL2)
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hlogL : 2000 * C₀ ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hlogpos : (0 : ℝ) < Real.log L := lt_of_lt_of_le (by positivity) hlogL
  have hmain := hL₀ α₀ hα₀pos (by linarith) L hLL₀
  -- estimate the three terms
  have hterm1 : C₀ * (α₀ * L) = (L : ℝ) / 1000 := by
    rw [hα₀]; field_simp
  have hterm2 : C₀ * ((L : ℝ) / Real.log L) ≤ (L : ℝ) / 2000 := by
    have hrw : C₀ * ((L : ℝ) / Real.log L) = (C₀ * L) / Real.log L := by ring
    rw [hrw, div_le_iff₀ hlogpos]
    nlinarith
  have hterm3 : C₀ * ((L : ℝ) ^ ((1 + α₀) / 2) * (Real.log L) ^ 2) ≤ (L : ℝ) / 2000 := by
    -- `log L ≤ 10 L^{1/10}` and `L^{(1+α₀)/2} ≤ L^{0.51}`
    have hL1' : (1 : ℝ) ≤ (L : ℝ) := le_trans (Real.one_le_exp (by positivity)) hexp
    have hlogbound : Real.log L ≤ 10 * (L : ℝ) ^ (1 / 10 : ℝ) := by
      have := Real.log_le_rpow_div (le_of_lt hLpos) (by norm_num : (0:ℝ) < 1/10)
      calc Real.log L ≤ (L : ℝ) ^ (1/10 : ℝ) / (1/10 : ℝ) := this
        _ = 10 * (L : ℝ) ^ (1/10 : ℝ) := by ring
    have hexpmono : (L : ℝ) ^ ((1 + α₀) / 2) ≤ (L : ℝ) ^ (51 / 100 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hL1'
      linarith
    have hsq : (Real.log L) ^ 2 ≤ 100 * (L : ℝ) ^ (1 / 5 : ℝ) := by
      have h0 : (0 : ℝ) ≤ Real.log L := le_of_lt hlogpos
      have h1 : (Real.log L) ^ 2 ≤ (10 * (L : ℝ) ^ (1/10 : ℝ)) ^ 2 := by
        apply pow_le_pow_left₀ h0 hlogbound
      have hpow2 : ((L : ℝ) ^ (1/10 : ℝ)) ^ (2 : ℕ) = (L : ℝ) ^ (1/5 : ℝ) := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ (1/10 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hLpos)]
        norm_num
      have h2 : (10 * (L : ℝ) ^ (1/10 : ℝ)) ^ 2 = 100 * (L : ℝ) ^ (1/5 : ℝ) := by
        rw [mul_pow, hpow2]; norm_num
      linarith [h1, h2]
    have hprod : (L : ℝ) ^ ((1 + α₀) / 2) * (Real.log L) ^ 2
        ≤ 100 * (L : ℝ) ^ (71 / 100 : ℝ) := by
      have hnn1 : (0 : ℝ) ≤ (L : ℝ) ^ ((1 + α₀) / 2) := le_of_lt (Real.rpow_pos_of_pos hLpos _)
      have hnn2 : (0 : ℝ) ≤ (Real.log L) ^ 2 := sq_nonneg _
      have step : (L : ℝ) ^ ((1 + α₀) / 2) * (Real.log L) ^ 2
          ≤ (L : ℝ) ^ (51/100 : ℝ) * (100 * (L : ℝ) ^ (1/5 : ℝ)) := by
        apply mul_le_mul hexpmono hsq hnn2 (le_of_lt (Real.rpow_pos_of_pos hLpos _))
      have hcomb : (L : ℝ) ^ (51/100 : ℝ) * (100 * (L : ℝ) ^ (1/5 : ℝ))
          = 100 * (L : ℝ) ^ (71/100 : ℝ) := by
        rw [show (100 : ℝ) * (L : ℝ) ^ (1/5 : ℝ) = (L : ℝ) ^ (1/5 : ℝ) * 100 by ring,
          ← mul_assoc, ← Real.rpow_add hLpos]
        norm_num
        ring
      linarith
    -- and `100 C₀ L^{0.71} ≤ L/2000`
    have hfinal : 100 * C₀ * (L : ℝ) ^ (71 / 100 : ℝ) ≤ (L : ℝ) / 2000 := by
      have hsplit : (L : ℝ) = (L : ℝ) ^ (71/100 : ℝ) * (L : ℝ) ^ (29/100 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hbig : 200000 * C₀ ≤ (L : ℝ) ^ (29 / 100 : ℝ) := by
        have h4 : ((200000 * C₀) ^ (4 : ℕ) : ℝ) ^ (29 / 100 : ℝ) ≤ (L : ℝ) ^ (29/100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hpow (by norm_num)
        have h5 : (200000 * C₀) ≤ ((200000 * C₀) ^ (4 : ℕ) : ℝ) ^ (29 / 100 : ℝ) := by
          rw [← Real.rpow_natCast (200000 * C₀) 4, ← Real.rpow_mul (by positivity)]
          nth_rewrite 1 [show (200000 * C₀ : ℝ) = (200000 * C₀) ^ (1 : ℝ) by
            rw [Real.rpow_one]]
          apply Real.rpow_le_rpow_of_exponent_le
          · nlinarith
          · norm_num
        linarith
      have hpos71 : (0 : ℝ) < (L : ℝ) ^ (71/100 : ℝ) := Real.rpow_pos_of_pos hLpos _
      nlinarith
    nlinarith [Real.rpow_pos_of_pos hLpos (71/100 : ℝ)]
  have hexpand : C₀ * (α₀ * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α₀) / 2) * (Real.log L) ^ 2)
      = C₀ * (α₀ * L) + C₀ * ((L : ℝ) / Real.log L)
        + C₀ * ((L : ℝ) ^ ((1 + α₀) / 2) * (Real.log L) ^ 2) := by ring
  rw [hexpand] at hmain
  linarith
end FactorialHypergraph
