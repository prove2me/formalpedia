-- Prove2me | solution 1 for FactorialHypergraph.sieveProduct_le_mul_hFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:48:10.347333+00:00
-- url     : https://prove2.me/submissions/728b6dfa-bc1a-49d0-a827-5c74175c7d1f

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes
import Theorems.hex_5d.hex_ec.Thm_FactorialHypergraph_sieveProduct_eq_chi
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_40.hex_22.Thm_FactorialHypergraph_eleven_le_of_chi5_eq_one


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (m : ℕ) (hm : 0 < m) (z : ℝ) :
    sieveProduct m z ≤ sieveProduct 1 z * hFactor m := by
  set Q1 := (sievePrimes 1 z).filter (fun ℓ => ℓ % 5 = 1 ∨ ℓ % 5 = 4) with hQ1
  set Qm := (sievePrimes m z).filter (fun ℓ => ℓ % 5 = 1 ∨ ℓ % 5 = 4) with hQm
  have hsub : Qm ⊆ Q1 := by
    intro ℓ hl
    simp only [hQm, hQ1, Finset.mem_filter] at hl ⊢
    obtain ⟨hlm, hchi⟩ := hl
    obtain ⟨hle, hp, h10m⟩ := mem_sievePrimes.mp hlm
    refine ⟨mem_sievePrimes.mpr ⟨hle, hp, ?_⟩, hchi⟩
    intro hdvd
    exact h10m (dvd_trans hdvd (by simp))
  have hfac : ∀ ℓ ∈ Q1, (0 : ℝ) < 1 - 2 / (ℓ : ℝ) := by
    intro ℓ hl
    simp only [hQ1, Finset.mem_filter] at hl
    obtain ⟨-, hp, -⟩ := mem_sievePrimes.mp hl.1
    have h11 : (11 : ℕ) ≤ ℓ := eleven_le_of_chi5_eq_one hp ((chi5_eq_one_iff ℓ).mpr hl.2)
    have h11' : (11 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h11
    have : (2 : ℝ) / (ℓ : ℝ) ≤ 2 / 11 := by gcongr
    linarith
  -- split the product over `Q1`
  have hsplit : ∏ ℓ ∈ Q1, (1 - 2 / (ℓ : ℝ))
      = (∏ ℓ ∈ Qm, (1 - 2 / (ℓ : ℝ))) * ∏ ℓ ∈ Q1 \ Qm, (1 - 2 / (ℓ : ℝ)) := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hsub).symm
  have hposQm : (0 : ℝ) < ∏ ℓ ∈ Qm, (1 - 2 / (ℓ : ℝ)) :=
    Finset.prod_pos (fun ℓ hl => hfac ℓ (hsub hl))
  have hposD : (0 : ℝ) < ∏ ℓ ∈ Q1 \ Qm, (1 - 2 / (ℓ : ℝ)) :=
    Finset.prod_pos (fun ℓ hl => hfac ℓ (Finset.mem_sdiff.mp hl).1)
  -- the deleted primes divide `m`
  have hdel : Q1 \ Qm ⊆ m.primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4) := by
    intro ℓ hl
    rw [Finset.mem_sdiff] at hl
    obtain ⟨hl1, hl2⟩ := hl
    simp only [hQ1, Finset.mem_filter] at hl1
    obtain ⟨hle, hp, h10⟩ := mem_sievePrimes.mp hl1.1
    have hdvdm : ℓ ∣ m := by
      by_contra hcon
      exact hl2 (by
        simp only [hQm, Finset.mem_filter]
        refine ⟨mem_sievePrimes.mpr ⟨hle, hp, ?_⟩, hl1.2⟩
        intro hdvd
        rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
        · exact h10 (by simpa using h)
        · exact hcon h)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvdm, hm.ne'⟩, hl1.2⟩
  have hone : ∀ p ∈ m.primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4),
      (1 : ℝ) ≤ (1 - 2 / (p : ℝ))⁻¹ := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have h11 : (11 : ℕ) ≤ p := eleven_le_of_chi5_eq_one hpp ((chi5_eq_one_iff p).mpr hp.2)
    have h11' : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h11
    have hd : (2 : ℝ) / (p : ℝ) ≤ 2 / 11 := by gcongr
    have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
    have hle1 : 1 - 2 / (p : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
      linarith
    exact (one_le_inv₀ hpos).mpr hle1
  have hinv : (∏ ℓ ∈ Q1 \ Qm, (1 - 2 / (ℓ : ℝ)))⁻¹ ≤ hFactor m := by
    rw [← Finset.prod_inv_distrib]
    have hsplit2 : hFactor m
        = (∏ ℓ ∈ Q1 \ Qm, (1 - 2 / (ℓ : ℝ))⁻¹)
          * ∏ p ∈ (m.primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4)) \ (Q1 \ Qm),
              (1 - 2 / (p : ℝ))⁻¹ := by
      rw [hFactor, mul_comm]
      exact (Finset.prod_sdiff hdel).symm
    have hDpos : (0 : ℝ) < ∏ ℓ ∈ Q1 \ Qm, (1 - 2 / (ℓ : ℝ))⁻¹ :=
      Finset.prod_pos (fun ℓ hl => inv_pos.mpr (hfac ℓ (Finset.mem_sdiff.mp hl).1))
    have hrest : (1 : ℝ)
        ≤ ∏ p ∈ (m.primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4)) \ (Q1 \ Qm),
            (1 - 2 / (p : ℝ))⁻¹ := by
      calc (1 : ℝ)
          = ∏ _p ∈ (m.primeFactors.filter (fun p => p % 5 = 1 ∨ p % 5 = 4)) \ (Q1 \ Qm),
              (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
              (fun p hp => hone p (Finset.mem_sdiff.mp hp).1)
    rw [hsplit2]
    nlinarith
  rw [sieveProduct_eq_chi, sieveProduct_eq_chi, ← hQm, ← hQ1]
  have hkey : ∏ ℓ ∈ Qm, (1 - 2 / (ℓ : ℝ))
      = (∏ ℓ ∈ Q1, (1 - 2 / (ℓ : ℝ))) * (∏ ℓ ∈ Q1 \ Qm, (1 - 2 / (ℓ : ℝ)))⁻¹ := by
    rw [hsplit]
    field_simp
  rw [hkey]
  have hQ1pos : (0 : ℝ) ≤ ∏ ℓ ∈ Q1, (1 - 2 / (ℓ : ℝ)) :=
    Finset.prod_nonneg (fun ℓ hl => (hfac ℓ hl).le)
  exact mul_le_mul_of_nonneg_left hinv hQ1pos
end FactorialHypergraph
