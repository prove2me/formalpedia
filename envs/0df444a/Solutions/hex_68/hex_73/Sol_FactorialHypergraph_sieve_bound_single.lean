-- Prove2me | solution 1 for FactorialHypergraph.sieve_bound_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:12:33.280472+00:00
-- url     : https://prove2.me/submissions/8a98ce85-746e-4e0e-967a-9e45f8bc6381

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Theorems.hex_48.hex_9a.Thm_FactorialHypergraph_rootCount_prod_primes
import Theorems.hex_a3.hex_06.Thm_FactorialHypergraph_card_filter_comp_eq_sum
import Theorems.hex_94.hex_07.Thm_FactorialHypergraph_coprime_of_mem_sieveDivisors
import Theorems.hex_63.hex_27.Thm_FactorialHypergraph_Gpoly_pos
import Theorems.hex_8f.hex_e3.Thm_FactorialHypergraph_abs_card_dvd_Gpoly_sub_le
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_5c.hex_a3.Thm_FactorialHypergraph_dimension_condition
import Theorems.hex_56.hex_24.Thm_FactorialHypergraph_dimension_condition_interval
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one
import Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes
import Theorems.hex_aa.hex_0d.Thm_FactorialHypergraph_rootCount_le_two
import Theorems.hex_96.hex_53.Thm_FactorialHypergraph_rootCount_of_mem_sievePrimes
import Theorems.hex_1a.hex_46.Thm_FactorialHypergraph_sieveProduct_factor_mem


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L m a : ℕ) (z D : ℝ), 0 < m → a < m → m ∣ fq a →
      2 ≤ z → z ≤ (L : ℝ) → z ^ (10 : ℕ) ≤ D →
      (((Tset L m a).filter (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
        ≤ C * (((Tset L m a).card : ℝ) * sieveProduct m z
            + ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D),
                (rootCount d : ℝ)) := by
  classical
  obtain ⟨C₁a, hC₁a0, hC₁a⟩ := dimension_condition
  obtain ⟨C₁b, hC₁b0, hC₁b⟩ := dimension_condition_interval
  set C₁ := max C₁a C₁b with hC₁def
  have hC₁0 : 0 ≤ C₁ := le_trans hC₁a0 (le_max_left _ _)
  obtain ⟨C, hCpos, hmain⟩ := hs C₁ 2 (1 / 2) hC₁0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hCpos, ?_⟩
  intro L m a z D hm ham hdvd hz2 hzL hD
  set T := Tset L m a with hT
  set G := Gpoly m a with hG
  set A := T.image G with hA
  set w : ℕ → ℝ := fun n => ((T.filter (fun t => G t = n)).card : ℝ) with hw
  set P := sievePrimes m z with hP
  set rho : ℕ → ℝ := fun n => (rootCount n : ℝ) with hrho
  have hz0 : (0 : ℝ) ≤ z := by linarith
  -- hypotheses of the sieve theorem
  have hApos : ∀ n ∈ A, 0 < n := by
    intro n hn
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hn
    exact Gpoly_pos hm hdvd t
  have hwnonneg : ∀ n, 0 ≤ w n := fun n => by positivity
  have hwsupp : ∀ n, n ∉ A → w n = 0 := by
    intro n hn
    simp only [hw, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hcon
    exact hn (Finset.mem_image.mpr ⟨t, ht, hcon⟩)
  have hX : ((T.card : ℝ)) = ∑ n ∈ A, w n := by
    simp only [hA, hw]
    have h := card_filter_comp_eq_sum T G (fun _ => True)
    simpa using h
  have hPprime : ∀ ℓ ∈ P, Nat.Prime ℓ := fun ℓ hl => (mem_sievePrimes.mp hl).2.1
  have hPle : ∀ ℓ ∈ P, (ℓ : ℝ) ≤ z := by
    intro ℓ hl
    have := (mem_sievePrimes.mp hl).1
    calc (ℓ : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ z := Nat.floor_le hz0
  have hrho0 : ∀ ℓ ∈ P, 0 ≤ rho ℓ := fun ℓ _ => by positivity
  have hrhok : ∀ ℓ ∈ P, rho ℓ ≤ 2 := by
    intro ℓ hl
    have := rootCount_le_two (hPprime ℓ hl)
    simp only [hrho]
    exact_mod_cast this
  have hrhoeps : ∀ ℓ ∈ P, rho ℓ / (ℓ : ℝ) ≤ 1 - 1 / 2 := by
    intro ℓ hl
    have hp := hPprime ℓ hl
    have hfac := (sieveProduct_factor_mem hl).1
    have hpos : (0 : ℝ) < (ℓ : ℝ) := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have h := rootCount_of_mem_sievePrimes hl
    split_ifs at h with hchi
    · have h11 : (11 : ℕ) ≤ ℓ := eleven_le_of_chi5_eq_one hp ((chi5_eq_one_iff ℓ).mpr hchi)
      have h11' : (11 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h11
      simp only [hrho, h]
      rw [div_le_iff₀ hpos]
      push_cast
      linarith
    · simp only [hrho, h]
      norm_num
  have hrhomul : ∀ S ⊆ P, rho (∏ ℓ ∈ S, ℓ) = ∏ ℓ ∈ S, rho ℓ := by
    intro S hSP
    simp only [hrho]
    rw [rootCount_prod_primes S (fun ℓ hl => hPprime ℓ (hSP hl)), Nat.cast_prod]
  have hdim : ∀ ww : ℝ, 2 ≤ ww →
      ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ ww), rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log ww + C₁ :=
    fun ww hww => le_trans (hC₁a P hPprime ww hww) (by
      have hle : C₁a ≤ C₁ := le_max_left _ _
      linarith)
  have hdimI : ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂), rho ℓ * Real.log ℓ / (ℓ : ℝ)
        ≤ Real.log (w₂ / w₁) + C₁ :=
    fun w₁ w₂ h1 h2 => le_trans (hC₁b P hPprime w₁ w₂ h1 h2) (by
      have hle : C₁b ≤ C₁ := le_max_right _ _
      linarith)
  have hconc := hmain A w P rho ((T.card : ℝ)) z D hApos hwnonneg hwsupp hX hPprime hPle hz2
    hrho0 hrhok hrhoeps hrhomul hdim hdimI hD
  -- the sifted sum dominates the count of prime values `> L`
  have hsift : (((Tset L m a).filter
      (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
      ≤ ∑ n ∈ A with (∀ ℓ ∈ P, ¬ (ℓ ∣ n)), w n := by
    simp only [hA, hw]
    rw [← card_filter_comp_eq_sum T G (fun n => ∀ ℓ ∈ P, ¬ (ℓ ∣ n))]
    have hsub : (Tset L m a).filter (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)
        ⊆ T.filter (fun t => ∀ ℓ ∈ P, ¬ (ℓ ∣ G t)) := by
      intro t ht
      simp only [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      intro ℓ hl hdv
      have hp := hPprime ℓ hl
      have hq : Nat.Prime (G t) := ht.2.1
      have : ℓ = G t := ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdv)
      have hlz : (ℓ : ℝ) ≤ z := hPle ℓ hl
      have hgt : (L : ℝ) < (G t : ℝ) := by exact_mod_cast ht.2.2
      rw [this] at hlz
      linarith
    exact_mod_cast Finset.card_le_card hsub
  -- the remainder terms
  have hrem : ∀ d ∈ (sieveDivisors P).filter (fun d => ((d : ℕ) : ℝ) ≤ D),
      |(∑ n ∈ A with (d ∣ n), w n) - ((T.card : ℝ)) * rho d / (d : ℝ)| ≤ rho d := by
    intro d hd
    obtain ⟨hcop, hdpos⟩ := coprime_of_mem_sieveDivisors (Finset.mem_filter.mp hd).1
    simp only [hA, hw]
    rw [← card_filter_comp_eq_sum T G (fun n => d ∣ n)]
    simpa [hrho, hT, hG, mul_div_assoc] using
      abs_card_dvd_Gpoly_sub_le (L := L) hm hdvd hdpos hcop
  have hremsum : (∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D),
        |(∑ n ∈ A with (d ∣ n), w n) - ((T.card : ℝ)) * rho d / (d : ℝ)|)
      ≤ ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D), (rootCount d : ℝ) :=
    Finset.sum_le_sum hrem
  have hVeq : ∏ ℓ ∈ P, (1 - rho ℓ / (ℓ : ℝ)) = sieveProduct m z := rfl
  calc (((Tset L m a).filter
        (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
      ≤ ∑ n ∈ A with (∀ ℓ ∈ P, ¬ (ℓ ∣ n)), w n := hsift
    _ ≤ C * (((T.card : ℝ)) * ∏ ℓ ∈ P, (1 - rho ℓ / (ℓ : ℝ))
          + ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D),
              |(∑ n ∈ A with (d ∣ n), w n) - ((T.card : ℝ)) * rho d / (d : ℝ)|) := hconc
    _ ≤ C * (((Tset L m a).card : ℝ) * sieveProduct m z
          + ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D),
              (rootCount d : ℝ)) := by
        rw [hVeq]
        exact mul_le_mul_of_nonneg_left (by linarith) hCpos.le
end FactorialHypergraph
