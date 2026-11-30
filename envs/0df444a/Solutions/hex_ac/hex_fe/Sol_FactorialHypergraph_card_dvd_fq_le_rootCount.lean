-- Prove2me | solution 1 for FactorialHypergraph.card_dvd_fq_le_rootCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:47:04.200785+00:00
-- url     : https://prove2.me/submissions/ba0fac45-213d-4518-ad7c-d1c07a18770f

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_08.hex_2a.Thm_FactorialHypergraph_card_le_rootCount
import Theorems.hex_d5.hex_7e.Thm_FactorialHypergraph_card_filter_mod_le
import Theorems.hex_57.hex_8f.Thm_FactorialHypergraph_fq_modEq


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p a : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (N : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.Icc 1 N) :
    (E.filter (fun i => p ^ a ∣ fq i)).card ≤ (N / p ^ a + 1) * rootCount p := by
  classical
  set M : ℕ := p ^ a with hM
  have hMpos : 0 < M := pow_pos hp.pos a
  set s : Finset ℕ := E.filter (fun i => M ∣ fq i) with hs
  have hfiber : ∀ b ∈ Finset.image (fun i => i % M) s, {i ∈ s | i % M = b}.card ≤ N / M + 1 := by
    intro b _
    refine le_trans (Finset.card_le_card ?_) (card_filter_mod_le M N b)
    intro i hi
    simp only [Finset.mem_filter, hs] at hi ⊢
    exact ⟨hE hi.1.1, hi.2⟩
  have hmain := Finset.card_le_mul_card_image s (N / M + 1) hfiber
  have himage : (Finset.image (fun i => i % M) s).card ≤ rootCount p := by
    refine card_le_rootCount hp hp5 ha _ ?_ ?_
    · intro r hr r' hr' hrr'
      simp only [Finset.mem_image, hs] at hr hr'
      obtain ⟨i, -, rfl⟩ := hr
      obtain ⟨j, -, rfl⟩ := hr'
      have h1 : i % M < M := Nat.mod_lt _ hMpos
      have h2 : j % M < M := Nat.mod_lt _ hMpos
      unfold Nat.ModEq at hrr'
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hrr'
    · intro r hr
      simp only [Finset.mem_image, hs, Finset.mem_filter] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have hcong : fq (i % M) ≡ fq i [MOD M] := fq_modEq (Nat.mod_modEq i M)
      have h0 : fq i ≡ 0 [MOD M] := (Nat.modEq_zero_iff_dvd).mpr hi.2
      exact (Nat.modEq_zero_iff_dvd).mp (hcong.trans h0)
  calc s.card ≤ (N / M + 1) * (Finset.image (fun i => i % M) s).card := hmain
    _ ≤ (N / M + 1) * rootCount p := Nat.mul_le_mul_left _ himage
end FactorialHypergraph
