-- Prove2me | solution 1 for SumsDifferences.NonShannon.pushWeight_copy_ci
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:47.852649+00:00
-- url     : https://prove2.me/submissions/c661037a-674f-4faa-b41f-fc48cee1cdcc

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_26.hex_ba.Thm_SumsDifferences_NonShannon_pushWeight_eq_sum_ite

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (K : ι → κ) [DecidableEq α] [DecidableEq β]
    (F : ι → α) (G : ι → β) (f : α) (g : β) (k : κ) :
    pushWeight (copySet s K) (copyW s p K) (fun q => (F q.1, G q.2, K q.1)) (f, g, k)
      = pushWeight s p (fun i => (F i, K i)) (f, k) * pushWeight s p (fun i => (G i, K i)) (g, k)
          / pushWeight s p K k := by
  classical
  rw [pushWeight_eq_sum_ite, pushWeight_eq_sum_ite, pushWeight_eq_sum_ite, copySet,
    Finset.sum_filter, Finset.sum_product, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [copyW, Prod.mk.injEq]
  by_cases hk : K i = K j
  · rw [if_pos hk]
    by_cases h1 : F i = f ∧ K i = k
    · by_cases h2 : G j = g ∧ K j = k
      · rw [if_pos ⟨h1.1, h2.1, h1.2⟩, if_pos h1, if_pos h2, h1.2]; ring
      · rw [if_neg (fun h => h2 ⟨h.2.1, hk ▸ h.2.2⟩), if_neg h2]; ring
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩), if_neg h1]; ring
  · rw [if_neg hk]
    by_cases h1 : F i = f ∧ K i = k
    · by_cases h2 : G j = g ∧ K j = k
      · exact absurd (h1.2.trans h2.2.symm) hk
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
end SumsDifferences.NonShannon
