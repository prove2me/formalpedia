-- Prove2me | solution 1 for FactorialHypergraph.smallCofactorSieve_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:27:43.204034+00:00
-- url     : https://prove2.me/submissions/83ec32ae-018d-4018-b9b3-64e4bd063c2b

import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Theorems.hex_1e.hex_51.Thm_FactorialHypergraph_card_smallCofactorSet_le_sum
import Theorems.hex_c0.hex_ff.Thm_FactorialHypergraph_card_prime_values_le
import Theorems.hex_ef.hex_33.Thm_FactorialHypergraph_rootCount_mul_hFactor_le
import Theorems.hex_ef.hex_08.Thm_FactorialHypergraph_sum_gMaj_div_le
import Theorems.hex_a4.hex_d4.Thm_FactorialHypergraph_sum_rootCount_div_sqrt_le


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2) := by
  classical
  obtain ⟨C, hC, Lc, hcard⟩ := card_prime_values_le hs
  obtain ⟨C₃, hC₃, hsum1⟩ := sum_gMaj_div_le
  refine ⟨max 1 (C * C₃ + 3 * C), le_max_left _ _, max Lc 8, ?_⟩
  intro α hα hα2 L hL
  set C₀ := max 1 (C * C₃ + 3 * C) with hC₀def
  have hLc : Lc ≤ L := le_trans (le_max_left _ _) hL
  have hL8 : 8 ≤ L := le_trans (le_max_right _ _) hL
  have hLR8 : (8:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL8
  have hL0 : (0:ℝ) < (L:ℝ) := by linarith
  have hL1 : (1:ℝ) ≤ (L:ℝ) := by linarith
  have hlogL1 : (1:ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 8) hLR8
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num, Real.log_pow] at h
    have h2 := Real.log_two_gt_d9
    push_cast at h
    linarith
  have hlogL0 : (0:ℝ) < Real.log L := by linarith
  -- the range of complementary factors
  set Y := ⌊(L:ℝ)^α⌋₊ with hYdef
  have hLa1 : (1:ℝ) ≤ (L:ℝ)^α := Real.one_le_rpow hL1 hα.le
  have hY1 : 1 ≤ Y := Nat.le_floor (by exact_mod_cast hLa1)
  have hY0 : (0:ℝ) < (Y:ℝ) := by exact_mod_cast hY1
  have hYle : (Y:ℝ) ≤ (L:ℝ)^α := Nat.floor_le (by positivity)
  have hYsqrt : (Y:ℝ) ≤ Real.sqrt L := by
    have h : (L:ℝ)^α ≤ (L:ℝ)^((1:ℝ)/2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.sqrt_eq_rpow]
    linarith
  have hlogY : Real.log Y ≤ α * Real.log L := by
    have h := Real.log_le_log hY0 hYle
    rwa [Real.log_rpow hL0] at h
  have hlogY0 : (0:ℝ) ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY1)
  -- the union bound
  have hub := card_smallCofactorSet_le_sum α L Y (fun m _ h => Nat.le_floor h)
  have hubR : ((smallCofactorSet α L).card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 Y, ∑ a ∈ (Finset.range m).filter (fun a => m ∣ fq a),
          (((Tset L m a).filter
            (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ) := by
    exact_mod_cast hub
  -- the bound for a single modulus `m`
  have hper : ∀ m ∈ Finset.Icc 1 Y,
      (∑ a ∈ (Finset.range m).filter (fun a => m ∣ fq a),
        (((Tset L m a).filter
          (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ))
      ≤ C * ((L:ℝ)/Real.log L) * (gMaj m / (m:ℝ))
        + C * Real.log L * Real.sqrt L * ((rootCount m : ℝ) / Real.sqrt m) := by
    intro m hm
    obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hm
    have hm0 : 0 < m := hm1
    have hmR1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm1
    have hmR0 : (0:ℝ) < (m:ℝ) := by linarith
    have hmsq : (m:ℝ) ≤ Real.sqrt L := le_trans (by exact_mod_cast hmY) hYsqrt
    have hbound : ∀ a ∈ (Finset.range m).filter (fun a => m ∣ fq a),
        (((Tset L m a).filter
          (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
        ≤ C * ((L : ℝ) * hFactor m / ((m : ℝ) * Real.log L)
              + Real.sqrt ((L : ℝ) / (m : ℝ)) * Real.log L) := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      exact hcard L hLc m hm0 hmsq a (Finset.mem_range.mp ha1) ha2
    have hsum := Finset.sum_le_sum hbound
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcardeq : (((Finset.range m).filter (fun a => m ∣ fq a)).card : ℝ)
        = (rootCount m : ℝ) := by
      norm_cast
    rw [hcardeq] at hsum
    refine hsum.trans ?_
    have hsqdiv : Real.sqrt ((L:ℝ)/(m:ℝ)) = Real.sqrt L / Real.sqrt m := by
      exact Real.sqrt_div hL0.le _
    rw [hsqdiv]
    have hexpand : (rootCount m : ℝ) * (C * ((L : ℝ) * hFactor m / ((m : ℝ) * Real.log L)
          + Real.sqrt L / Real.sqrt m * Real.log L))
        = C * ((L:ℝ)/Real.log L) * (((rootCount m : ℝ) * hFactor m) / (m:ℝ))
          + C * Real.log L * Real.sqrt L * ((rootCount m : ℝ) / Real.sqrt m) := by
      field_simp
    rw [hexpand]
    have hmaj : (rootCount m : ℝ) * hFactor m ≤ gMaj m := rootCount_mul_hFactor_le (by omega)
    have hfac : (0:ℝ) ≤ C * ((L:ℝ)/Real.log L) := by positivity
    have : C * ((L:ℝ)/Real.log L) * (((rootCount m : ℝ) * hFactor m) / (m:ℝ))
        ≤ C * ((L:ℝ)/Real.log L) * (gMaj m / (m:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hfac
      gcongr
    linarith
  have hstep := le_trans hubR (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hstep
  -- the two sums over complementary factors
  have hS1 := hsum1 Y hY1
  have hS2 := sum_rootCount_div_sqrt_le Y
  have hterm1 : C * ((L:ℝ)/Real.log L) * (∑ m ∈ Finset.Icc 1 Y, gMaj m / (m:ℝ))
      ≤ C * C₃ * (α * (L:ℝ) + (L:ℝ)/Real.log L) := by
    have h1 : C * ((L:ℝ)/Real.log L) * (∑ m ∈ Finset.Icc 1 Y, gMaj m / (m:ℝ))
        ≤ C * ((L:ℝ)/Real.log L) * (C₃ * (1 + Real.log Y)) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : C * ((L:ℝ)/Real.log L) * (C₃ * (1 + Real.log Y))
        ≤ C * ((L:ℝ)/Real.log L) * (C₃ * (1 + α * Real.log L)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hC₃.le
      linarith
    have h3 : C * ((L:ℝ)/Real.log L) * (C₃ * (1 + α * Real.log L))
        = C * C₃ * (α * (L:ℝ) + (L:ℝ)/Real.log L) := by
      field_simp
      ring
    linarith
  have hterm2 : C * Real.log L * Real.sqrt L
        * (∑ m ∈ Finset.Icc 1 Y, (rootCount m : ℝ) / Real.sqrt m)
      ≤ 3 * C * ((L:ℝ)^((1+α)/2) * (Real.log L)^2) := by
    have h1 : C * Real.log L * Real.sqrt L
          * (∑ m ∈ Finset.Icc 1 Y, (rootCount m : ℝ) / Real.sqrt m)
        ≤ C * Real.log L * Real.sqrt L * (2 * Real.sqrt Y * (1 + Real.log Y)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have hprod : Real.sqrt L * Real.sqrt Y ≤ (L:ℝ)^((1+α)/2) := by
      have h2 : Real.sqrt (Y:ℝ) ≤ (L:ℝ)^(α/2) := by
        have h3 : Real.sqrt (Y:ℝ) ≤ Real.sqrt ((L:ℝ)^α) := Real.sqrt_le_sqrt hYle
        have hrw : Real.sqrt ((L:ℝ)^α) = (L:ℝ)^(α/2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
          ring_nf
        rwa [hrw] at h3
      have h4 : Real.sqrt (L:ℝ) = (L:ℝ)^((1:ℝ)/2) := Real.sqrt_eq_rpow _
      rw [h4]
      calc (L:ℝ)^((1:ℝ)/2) * Real.sqrt Y ≤ (L:ℝ)^((1:ℝ)/2) * (L:ℝ)^(α/2) := by
            apply mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (L:ℝ)^((1+α)/2) := by
            rw [← Real.rpow_add hL0]; ring_nf
    have hlogfac : (1 + Real.log Y) * Real.log L ≤ (3/2) * (Real.log L)^2 := by
      nlinarith [hlogY, hlogL1, hα2, hα, Real.log_nonneg (by exact_mod_cast hY1 : (1:ℝ) ≤ (Y:ℝ))]
    have h5 : C * Real.log L * Real.sqrt L * (2 * Real.sqrt Y * (1 + Real.log Y))
        = 2 * C * (Real.sqrt L * Real.sqrt Y) * ((1 + Real.log Y) * Real.log L) := by ring
    have h6 : 2 * C * (Real.sqrt L * Real.sqrt Y) * ((1 + Real.log Y) * Real.log L)
        ≤ 2 * C * ((L:ℝ)^((1+α)/2)) * ((3/2) * (Real.log L)^2) := by
      have hA : (0:ℝ) ≤ Real.sqrt L * Real.sqrt Y := by positivity
      have hB : (0:ℝ) ≤ (1 + Real.log Y) * Real.log L := by positivity
      have hC2 : (0:ℝ) ≤ 2 * C := by linarith
      have hstep : (Real.sqrt L * Real.sqrt Y) * ((1 + Real.log Y) * Real.log L)
          ≤ (L:ℝ)^((1+α)/2) * ((3/2) * (Real.log L)^2) :=
        mul_le_mul hprod hlogfac hB (Real.rpow_nonneg hL0.le _)
      calc 2 * C * (Real.sqrt L * Real.sqrt Y) * ((1 + Real.log Y) * Real.log L)
          = 2 * C * ((Real.sqrt L * Real.sqrt Y) * ((1 + Real.log Y) * Real.log L)) := by ring
        _ ≤ 2 * C * ((L:ℝ)^((1+α)/2) * ((3/2) * (Real.log L)^2)) :=
            mul_le_mul_of_nonneg_left hstep hC2
        _ = 2 * C * ((L:ℝ)^((1+α)/2)) * ((3/2) * (Real.log L)^2) := by ring
    have h7 : 2 * C * ((L:ℝ)^((1+α)/2)) * ((3/2) * (Real.log L)^2)
        = 3 * C * ((L:ℝ)^((1+α)/2) * (Real.log L)^2) := by ring
    linarith
  -- final combination
  have hX1 : (0:ℝ) ≤ α * (L:ℝ) := by positivity
  have hX2 : (0:ℝ) ≤ (L:ℝ)/Real.log L := by positivity
  have hX3 : (0:ℝ) ≤ (L:ℝ)^((1+α)/2) * (Real.log L)^2 := by positivity
  have hle1 : C * C₃ ≤ C₀ := le_trans (by linarith) (le_max_right 1 (C * C₃ + 3 * C))
  have hle2 : 3 * C ≤ C₀ := le_trans (by nlinarith) (le_max_right 1 (C * C₃ + 3 * C))
  have e1 : C * C₃ * (α * (L:ℝ) + (L:ℝ)/Real.log L)
      ≤ C₀ * (α * (L:ℝ) + (L:ℝ)/Real.log L) :=
    mul_le_mul_of_nonneg_right hle1 (by linarith)
  have e2 : 3 * C * ((L:ℝ)^((1+α)/2) * (Real.log L)^2)
      ≤ C₀ * ((L:ℝ)^((1+α)/2) * (Real.log L)^2) :=
    mul_le_mul_of_nonneg_right hle2 hX3
  have e3 : C₀ * (α * (L:ℝ) + (L:ℝ)/Real.log L)
        + C₀ * ((L:ℝ)^((1+α)/2) * (Real.log L)^2)
      = C₀ * (α * (L:ℝ) + (L:ℝ)/Real.log L + (L:ℝ)^((1+α)/2) * (Real.log L)^2) := by ring
  linarith
end FactorialHypergraph
