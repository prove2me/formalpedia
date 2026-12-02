-- Prove2me | solution 1 for HKOT23.product_moment_replacement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:14.229928+00:00
-- url     : https://prove2.me/submissions/38329ae6-7c3a-40aa-b469-0525b5da285f

import Mathlib
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {I : Type*} (s : Finset I)
    (f g : I → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hprod : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) hgs
    have hfa := hf a (Finset.mem_insert_self a s)
    calc
      _ = ‖f a*((∏ i ∈ s, f i)-(∏ i ∈ s, g i))+
          (f a-g a)*(∏ i ∈ s, g i)‖ := by congr 1; ring
      _ ≤ ‖f a*((∏ i ∈ s, f i)-(∏ i ∈ s, g i))‖+
          ‖(f a-g a)*(∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ ≤ 1*(∑ i ∈ s, ‖f i-g i‖)+‖f a-g a‖*1 := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hfa (ih hfs hgs) (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ = _ := by ring
