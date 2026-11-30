-- Prove2me | solution 1 for FactorialHypergraph.dimension_condition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:45:26.206391+00:00
-- url     : https://prove2.me/submissions/e65ca3ab-1238-4f10-bdbd-95102e2b04a3

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_72.hex_30.Thm_FactorialHypergraph_mertensRoots_unconditional


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ P : Finset ℕ, (∀ ℓ ∈ P, Nat.Prime ℓ) → ∀ w : ℝ, 2 ≤ w →
      ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ w), (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ)
        ≤ Real.log w + C₁ := by
  obtain ⟨C, hC0, hC⟩ := mertensRoots_unconditional
  refine ⟨C, hC0, ?_⟩
  intro P hP w hw
  have hw0 : (0 : ℝ) < w := by linarith
  set W := ⌊w⌋₊ with hW
  have hW2 : 2 ≤ W := by
    rw [hW]
    exact Nat.le_floor (by exact_mod_cast hw)
  -- termwise comparison and inclusion into `primesLE W`
  have hsub : (P.filter (fun ℓ => ((ℓ : ℕ) : ℝ) ≤ w)) ⊆ primesLE W := by
    intro ℓ hl
    simp only [Finset.mem_filter] at hl
    refine mem_primesLE.mpr ⟨?_, hP ℓ hl.1⟩
    exact Nat.le_floor hl.2
  have hterm : ∀ ℓ ∈ P.filter (fun ℓ => ((ℓ : ℕ) : ℝ) ≤ w),
      (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ)
        ≤ (rootCount ℓ : ℝ) * Real.log ℓ / ((ℓ : ℝ) - 1) := by
    intro ℓ hl
    have hp : ℓ.Prime := hP ℓ (Finset.mem_filter.mp hl).1
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
    have hnum : 0 ≤ (rootCount ℓ : ℝ) * Real.log ℓ :=
      mul_nonneg (by positivity) (Real.log_natCast_nonneg ℓ)
    gcongr <;> linarith
  have hnonneg : ∀ ℓ ∈ primesLE W, 0 ≤ (rootCount ℓ : ℝ) * Real.log ℓ / ((ℓ : ℝ) - 1) := by
    intro ℓ hl
    have hp : ℓ.Prime := (mem_primesLE.mp hl).2
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg ℓ)) (by linarith)
  have hlogW : Real.log W ≤ Real.log w := by
    apply Real.log_le_log
    · have : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW2
      linarith
    · exact Nat.floor_le hw0.le
  calc ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ w), (rootCount ℓ : ℝ) * Real.log ℓ / (ℓ : ℝ)
      ≤ ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ w), (rootCount ℓ : ℝ) * Real.log ℓ / ((ℓ : ℝ) - 1) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ ℓ ∈ primesLE W, (rootCount ℓ : ℝ) * Real.log ℓ / ((ℓ : ℝ) - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnonneg i hi)
    _ ≤ Real.log W + C := hC W hW2
    _ ≤ Real.log w + C := by linarith
end FactorialHypergraph
