-- Prove2me | solution 1 for FactorialHypergraph.exists_good_indices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:15.022509+00:00
-- url     : https://prove2.me/submissions/7867acad-0005-469c-80a6-ebd1cc6197c9

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_f1.hex_7e.Thm_FactorialHypergraph_mem_largePrimeFactorSet
import Theorems.hex_d6.hex_97.Thm_FactorialHypergraph_mem_smallCofactorSet


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : AnalyticInputs) {α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1 / 2)
    (hsieve : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ((smallCofactorSet α₀ L).card : ℝ) ≤ (L : ℝ) / 500) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ (S : Finset ℕ) (q : ℕ → ℕ),
      9 * (L : ℝ) / 100 ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, 2 ≤ i ∧ i + 2 ≤ L ∧ (q i).Prime ∧ q i ∣ fq i ∧ L < q i ∧
        (q i : ℝ) < 2 * (L : ℝ) ^ (2 - α₀) := by
  classical
  obtain ⟨N₀, hN₀⟩ := h.largePrimeFactor
  obtain ⟨L₁, hL₁⟩ := hsieve
  refine ⟨max (max N₀ L₁) (max 250 ⌈Real.exp 500⌉₊), ?_⟩
  intro L hL
  have hN₀L : N₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL₁L : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL250 : 250 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hceil : ⌈Real.exp 500⌉₊ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hexpL : Real.exp 500 ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexpL
  have hlogL : (500 : ℝ) ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hexpL
    rwa [Real.log_exp] at this
  have hL250R : (250 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL250
  -- the three sets involved
  set A : Finset ℕ := largePrimeFactorSet L with hA
  set E : Finset ℕ := smallCofactorSet α₀ L with hE
  set D : Finset ℕ := (Finset.Icc 1 L).filter (fun i => ¬ (L ≤ 10 * i ∧ i + 2 ≤ L)) with hD
  set S : Finset ℕ := A \ (D ∪ E) with hSdef
  -- the discarded indices are few
  have hDcard : (D.card : ℝ) ≤ (L : ℝ) / 10 + 2 := by
    have hsub : D ⊆ Finset.Icc 1 (L / 10) ∪ ({L - 1, L} : Finset ℕ) := by
      intro i hi
      rw [hD, Finset.mem_filter, Finset.mem_Icc] at hi
      obtain ⟨⟨hi1, hi2⟩, hi3⟩ := hi
      rcases Nat.lt_or_ge (10 * i) L with hlt | hge
      · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hi1, ?_⟩)
        omega
      · refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    have hcard1 : (Finset.Icc 1 (L / 10) ∪ ({L - 1, L} : Finset ℕ)).card ≤ L / 10 + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      have h1 : (Finset.Icc 1 (L / 10)).card = L / 10 := by simp
      have h2 : ({L - 1, L} : Finset ℕ).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    have hnat : D.card ≤ L / 10 + 2 := le_trans (Finset.card_le_card hsub) hcard1
    have hdiv : ((L / 10 : ℕ) : ℝ) ≤ (L : ℝ) / 10 := by
      have := Nat.cast_div_le (α := ℝ) (m := L) (n := 10)
      simpa using this
    have hcast : (D.card : ℝ) ≤ ((L / 10 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hEcard : (E.card : ℝ) ≤ (L : ℝ) / 500 := hL₁ L hL₁L
  have hAcard : (L : ℝ) / 5 ≤ (A.card : ℝ) := hN₀ L hN₀L
  have hcards : A.card ≤ S.card + D.card + E.card := by
    have h1 : A.card ≤ S.card + (D ∪ E).card := by
      rw [hSdef]; exact Finset.card_le_card_sdiff_add_card
    have h2 : (D ∪ E).card ≤ D.card + E.card := Finset.card_union_le _ _
    omega
  have hScard : 9 * (L : ℝ) / 100 ≤ (S.card : ℝ) := by
    have hcast : (A.card : ℝ) ≤ (S.card : ℝ) + (D.card : ℝ) + (E.card : ℝ) := by
      exact_mod_cast hcards
    linarith
  -- basic membership facts for the surviving indices
  have hmem : ∀ i ∈ S, (1 ≤ i ∧ i ≤ L) ∧ (L ≤ 10 * i ∧ i + 2 ≤ L) ∧ i ∉ E ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ fq i ∧ (i : ℝ) * Real.log i / 40 < p := by
    intro i hi
    rw [hSdef, Finset.mem_sdiff, Finset.mem_union] at hi
    obtain ⟨hiA, hiDE⟩ := hi
    push_neg at hiDE
    rw [hA, mem_largePrimeFactorSet] at hiA
    obtain ⟨⟨hi1, hi2⟩, hex⟩ := hiA
    refine ⟨⟨hi1, hi2⟩, ?_, hiDE.2, hex⟩
    by_contra hcon
    exact hiDE.1 (by rw [hD, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hi1, hi2⟩, hcon⟩)
  -- choose a large prime factor for each index
  have hchoice : ∀ i : ℕ, ∃ p : ℕ,
      i ∈ S → (p.Prime ∧ p ∣ fq i ∧ (i : ℝ) * Real.log i / 40 < p) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨-, -, -, p, hp⟩ := hmem i hi
      exact ⟨p, fun _ => hp⟩
    · exact ⟨2, fun hcon => absurd hcon hi⟩
  choose q hq using hchoice
  refine ⟨S, q, hScard, ?_⟩
  intro i hi
  obtain ⟨⟨hi1, hi2⟩, ⟨hi10, hi2L⟩, hiE, -⟩ := hmem i hi
  obtain ⟨hqp, hqd, hqlarge⟩ := hq i hi
  have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
  have hi10R : (L : ℝ) ≤ 10 * (i : ℝ) := by exact_mod_cast hi10
  -- `log i ≥ 400`
  have hlogi : (400 : ℝ) ≤ Real.log i := by
    have h10 : Real.log 10 ≤ 9 := by
      have := Real.log_le_sub_one_of_pos (x := (10 : ℝ)) (by norm_num)
      linarith
    have hmul : Real.log (10 * (i : ℝ)) = Real.log 10 + Real.log i :=
      Real.log_mul (by norm_num) (ne_of_gt hiR)
    have hmono : Real.log L ≤ Real.log (10 * (i : ℝ)) := Real.log_le_log hLpos hi10R
    linarith
  -- `L < q i`
  have hqL : (L : ℝ) < (q i : ℝ) := by
    have hkey : (L : ℝ) ≤ (i : ℝ) * Real.log i / 40 := by
      have h1 : (L : ℝ) / 10 ≤ (i : ℝ) := by linarith
      nlinarith
    linarith
  have hqLnat : L < q i := by exact_mod_cast hqL
  refine ⟨by omega, hi2L, hqp, hqd, hqLnat, ?_⟩
  -- the complementary factor is large, hence `q i` is small
  obtain ⟨m, hm⟩ := hqd
  have hmbig : (L : ℝ) ^ α₀ < (m : ℝ) := by
    by_contra hcon
    push_neg at hcon
    refine hiE (?_)
    rw [hE, mem_smallCofactorSet]
    exact ⟨⟨hi1, hi2⟩, m, q i, hqp, by rw [hm]; ring, hcon, hqLnat⟩
  have hfqle : (fq i : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
    have hnat : fq i ≤ 2 * L ^ 2 := by
      have hle : i ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hi2 2
      have hLsq : 3 * L + 1 ≤ L ^ 2 := by nlinarith
      simp only [fq]
      omega
    exact_mod_cast hnat
  have hrpow : (L : ℝ) ^ (2 - α₀) * (L : ℝ) ^ α₀ = (L : ℝ) ^ 2 := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hpowpos : (0 : ℝ) < (L : ℝ) ^ α₀ := Real.rpow_pos_of_pos hLpos _
  have hqpos : (0 : ℝ) < (q i : ℝ) := by
    have := hqp.pos
    exact_mod_cast this
  have hfq : (fq i : ℝ) = (q i : ℝ) * (m : ℝ) := by exact_mod_cast congrArg (fun t : ℕ => (t : ℝ)) hm
  have hprod : (q i : ℝ) * (L : ℝ) ^ α₀ < (2 * (L : ℝ) ^ (2 - α₀)) * (L : ℝ) ^ α₀ := by
    have h1 : (q i : ℝ) * (L : ℝ) ^ α₀ < (q i : ℝ) * (m : ℝ) :=
      mul_lt_mul_of_pos_left hmbig hqpos
    have h2 : (2 * (L : ℝ) ^ (2 - α₀)) * (L : ℝ) ^ α₀ = 2 * (L : ℝ) ^ 2 := by
      rw [mul_assoc, hrpow]
    rw [h2]
    calc (q i : ℝ) * (L : ℝ) ^ α₀ < (q i : ℝ) * (m : ℝ) := h1
      _ = (fq i : ℝ) := hfq.symm
      _ ≤ 2 * (L : ℝ) ^ 2 := hfqle
  exact lt_of_mul_lt_mul_right hprod (le_of_lt hpowpos)
end FactorialHypergraph
