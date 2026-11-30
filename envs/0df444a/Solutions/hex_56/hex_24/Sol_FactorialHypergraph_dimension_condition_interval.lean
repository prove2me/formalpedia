-- Prove2me | solution 1 for FactorialHypergraph.dimension_condition_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:46:19.384586+00:00
-- url     : https://prove2.me/submissions/3b445f72-9830-4161-a3b5-9b34c498c31b

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_88.hex_50.Thm_FactorialHypergraph_mertensRoots_lower
import Theorems.hex_59.hex_c9.Thm_FactorialHypergraph_mertensRoots_upper_div_p


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ P : Finset ℕ, (∀ ℓ ∈ P, Nat.Prime ℓ) → ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ)
        ≤ Real.log (w₂ / w₁) + C₁ := by
  classical
  obtain ⟨Cu, hCu0, hCu⟩ := mertensRoots_upper_div_p
  obtain ⟨Cl, hCl0, hCl⟩ := mertensRoots_lower
  refine ⟨Cu + Cl + Real.log 2, by positivity, ?_⟩
  intro P hP w₁ w₂ hw₁ hw₁₂
  have hw₁0 : (0 : ℝ) < w₁ := by linarith
  have hw₂0 : (0 : ℝ) < w₂ := by linarith
  set W₁ := ⌊w₁⌋₊ with hW₁
  set W₂ := ⌊w₂⌋₊ with hW₂
  have hW₁2 : 2 ≤ W₁ := Nat.le_floor (by exact_mod_cast hw₁)
  have hW₂2 : 2 ≤ W₂ := Nat.le_floor (by exact_mod_cast (le_trans hw₁ hw₁₂))
  have hW₁₂ : W₁ ≤ W₂ := Nat.floor_le_floor hw₁₂
  -- the terms are nonnegative
  have hterm_nonneg : ∀ ℓ : ℕ, ℓ.Prime → 0 ≤ (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ) := by
    intro ℓ hℓ
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
    have : (0 : ℝ) ≤ Real.log ℓ := Real.log_natCast_nonneg ℓ
    positivity
  -- the filtered set sits inside `primesLE W₂ \ primesLE W₁`
  have hsub : (P.filter (fun ℓ => w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂))
      ⊆ primesLE W₂ \ primesLE W₁ := by
    intro ℓ hl
    simp only [Finset.mem_filter] at hl
    obtain ⟨hlP, hl1, hl2⟩ := hl
    have hp : ℓ.Prime := hP ℓ hlP
    have hle : ℓ ≤ W₂ := Nat.le_floor hl2
    have hgt : W₁ < ℓ := by
      have hfl : (W₁ : ℝ) ≤ w₁ := Nat.floor_le hw₁0.le
      exact_mod_cast lt_of_le_of_lt hfl hl1
    refine Finset.mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨hle, hp⟩, ?_⟩
    intro hcon
    exact absurd (mem_primesLE.mp hcon).1 (by omega)
  have hsubW : primesLE W₁ ⊆ primesLE W₂ := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_primesLE.mp hp
    exact mem_primesLE.mpr ⟨le_trans h1 hW₁₂, h2⟩
  have hsplit : ∑ p ∈ primesLE W₂ \ primesLE W₁, (rootCount p : ℝ) * Real.log p / (p : ℝ)
      = (∑ p ∈ primesLE W₂, (rootCount p : ℝ) * Real.log p / (p : ℝ))
        - ∑ p ∈ primesLE W₁, (rootCount p : ℝ) * Real.log p / (p : ℝ) := by
    rw [eq_sub_iff_add_eq, Finset.sum_sdiff hsubW]
  -- the two Mertens estimates
  have hupper := hCu W₂ hW₂2
  have hlower := hCl W₁ (by omega)
  have hlogW₂ : Real.log W₂ ≤ Real.log w₂ :=
    Real.log_le_log (by positivity) (Nat.floor_le hw₂0.le)
  have hlogW₁ : Real.log w₁ - Real.log 2 ≤ Real.log W₁ := by
    have hhalf : w₁ / 2 ≤ (W₁ : ℝ) := by
      have h1 : w₁ - 1 ≤ (W₁ : ℝ) := by
        have := Nat.sub_one_lt_floor w₁
        linarith
      linarith
    have h2 : Real.log (w₁ / 2) ≤ Real.log W₁ := Real.log_le_log (by positivity) hhalf
    rwa [Real.log_div hw₁0.ne' (by norm_num)] at h2
  have hlogdiv : Real.log (w₂ / w₁) = Real.log w₂ - Real.log w₁ :=
    Real.log_div hw₂0.ne' hw₁0.ne'
  calc ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
        (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ)
      ≤ ∑ p ∈ primesLE W₂ \ primesLE W₁, (rootCount p : ℝ) * Real.log p / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p hp _ => hterm_nonneg p (mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2)
    _ = (∑ p ∈ primesLE W₂, (rootCount p : ℝ) * Real.log p / (p : ℝ))
          - ∑ p ∈ primesLE W₁, (rootCount p : ℝ) * Real.log p / (p : ℝ) := hsplit
    _ ≤ Real.log (w₂ / w₁) + (Cu + Cl + Real.log 2) := by rw [hlogdiv]; linarith
end FactorialHypergraph
