-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:09:54.462662+00:00
-- url     : https://prove2.me/submissions/2f1cb566-35c5-4146-ad49-3ad5c003c682

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_98.hex_3f.Thm_FactorialHypergraph_mem_smoothSet
import Theorems.hex_e7.hex_44.Thm_FactorialHypergraph_logProd_upper
import Theorems.hex_56.hex_62.Thm_FactorialHypergraph_card_smoothSet_le
import Theorems.hex_5b.hex_45.Thm_FactorialHypergraph_card_discard_le
import Theorems.hex_82.hex_51.Thm_FactorialHypergraph_card_small_indices_le
import Theorems.hex_a9.hex_90.Thm_FactorialHypergraph_mem_largePrimeFactorSetC


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {c kap : ℝ} (hc : 8 ≤ c) (hc' : c ≤ 1000)
    (hkap1 : 1 ≤ kap) (hkap2 : kap ≤ 2) (hnum : 2 * kap / c ≤ 0.27)
    (hmert : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1) ≤ Real.log N + C)
    (hpicount : ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ kap * (y : ℝ) / Real.log y) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSetC c N).card : ℝ) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hmert
  obtain ⟨y₁, hy₁⟩ := hpicount
  have hcpos : (0 : ℝ) < c := by linarith
  set T : ℝ := 50 * (C + 16) + 20000 with hT
  refine ⟨max y₁ (⌈Real.exp T⌉₊ + 4), ?_⟩
  intro N hN
  have hNy₁ : y₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNexp : ⌈Real.exp T⌉₊ + 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN4 : 4 ≤ N := by omega
  have hexpN : Real.exp T ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈Real.exp T⌉₊ ≤ N))
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexpN
  have hlogT : T ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos T) hexpN
    rwa [Real.log_exp] at this
  have hT0 : (20000 : ℝ) ≤ T := by rw [hT]; linarith
  have hlogN : (20000 : ℝ) ≤ Real.log N := le_trans hT0 hlogT
  -- the prime counting bounds
  have hpi1 : ((primesLE N).card : ℝ) ≤ 2 * (N : ℝ) / Real.log N := by
    refine le_trans (hy₁ N hNy₁) ?_
    rw [div_le_div_iff_of_pos_right (by linarith : (0:ℝ) < Real.log N)]
    nlinarith
  -- the smooth set
  have hupper := logProd_upper hC hN4 (by linarith) hpi1
  have hsmooth : ((smoothSet N).card : ℝ) ≤ 0.52 * (N : ℝ) :=
    card_smoothSet_le (by linarith) (by omega) (by rw [← hT] at *; linarith) hupper
  -- the small indices
  have hsmall := card_small_indices_le (N := N) (by linarith)
  -- the discarded indices
  set y : ℕ := ⌊(N : ℝ) * Real.log N / c⌋₊ with hy
  have hyN : N ≤ y := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hcpos]
    nlinarith
  have hyle : (y : ℝ) ≤ (N : ℝ) * Real.log N / c := Nat.floor_le (by positivity)
  have hdisc0 : ((discardSet N y).card : ℝ) ≤ (2 * kap / c) * (N : ℝ) :=
    card_discard_le hc (by linarith) (by linarith) hyN hyle (hy₁ y (le_trans hNy₁ hyN))
  have hdisc : ((discardSet N y).card : ℝ) ≤ 0.27 * (N : ℝ) :=
    le_trans hdisc0 (by nlinarith)
  -- the covering of `[1, N]`
  set B₁ : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun i : ℕ => ¬ ((N : ℝ) / Real.log N < (i : ℝ))) with hB₁
  have hcover : Finset.Icc 1 N ⊆
      largePrimeFactorSetC c N ∪ B₁ ∪ smoothSet N ∪ discardSet N y := by
    intro i hi
    by_contra hcon
    simp only [Finset.mem_union, not_or] at hcon
    obtain ⟨⟨⟨hA, hb₁⟩, hb₂⟩, hb₃⟩ := hcon
    obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    have hbig : (N : ℝ) / Real.log N < (i : ℝ) := by
      by_contra hle
      exact hb₁ (Finset.mem_filter.mpr ⟨hi, hle⟩)
    have hex : ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ i < q := by
      by_contra hno
      push_neg at hno
      exact hb₂ (mem_smoothSet.mpr ⟨⟨hi1, hiN⟩, hbig, hno⟩)
    obtain ⟨q, hqp, hqd, hqi⟩ := hex
    have hqy : y < q := by
      by_contra hle
      push_neg at hle
      exact hb₃ (Finset.mem_filter.mpr ⟨hi, ⟨q, hqp, hqd, hqi, hle⟩⟩)
    refine hA (mem_largePrimeFactorSetC.mpr ⟨⟨hi1, hiN⟩, q, hqp, hqd, ?_⟩)
    have h1 : (N : ℝ) * Real.log N / c < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((y : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hqy
    have hiR : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
    have hi1R : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hlogi : Real.log i ≤ Real.log N := Real.log_le_log (by linarith) hiR
    have hlogi0 : (0 : ℝ) ≤ Real.log i := Real.log_nonneg hi1R
    have h3 : (i : ℝ) * Real.log i ≤ (N : ℝ) * Real.log N := by nlinarith
    have h4 : (i : ℝ) * Real.log i / c ≤ (N : ℝ) * Real.log N / c := by gcongr
    linarith
  -- counting
  have hcards : N ≤ (largePrimeFactorSetC c N).card + B₁.card + (smoothSet N).card
      + (discardSet N y).card := by
    have h1 := Finset.card_le_card hcover
    rw [Nat.card_Icc] at h1
    have h2 := Finset.card_union_le (largePrimeFactorSetC c N ∪ B₁ ∪ smoothSet N)
      (discardSet N y)
    have h3 := Finset.card_union_le (largePrimeFactorSetC c N ∪ B₁) (smoothSet N)
    have h4 := Finset.card_union_le (largePrimeFactorSetC c N) B₁
    omega
  have hcardsR : (N : ℝ) ≤ ((largePrimeFactorSetC c N).card : ℝ) + (B₁.card : ℝ)
      + ((smoothSet N).card : ℝ) + ((discardSet N y).card : ℝ) := by
    exact_mod_cast hcards
  linarith [hsmall, hsmooth, hdisc]
end FactorialHypergraph
