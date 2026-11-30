-- Prove2me | solution 1 for Erdos274.ApexCharging.W_shift_union_add_defect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:00.890865+00:00
-- url     : https://prove2.me/submissions/b83432b6-0974-4b99-8b80-9d3ecb038cb7

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_ed.hex_de.Thm_Erdos274_ApexCharging_shift_mono_up
public import Theorems.hex_1b.hex_38.Thm_Erdos274_ExpWeight_W_shift
public import Theorems.hex_6b.hex_32.Thm_Erdos274_ExpWeight_W_union_add_inter
public import Theorems.hex_a1.hex_32.Thm_Erdos274_ExpWeight_W_union_of_disjoint
public import Theorems.hex_a8.hex_23.Thm_Erdos274_ExpWeight_w_add


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
variable [Fintype ι]
omit [DecidableEq ι]
namespace Erdos274.ApexCharging
theorem _root_.solution (r : ι → ℝ≥0∞) (H : Set (ι → ℕ)) (e f : ι → ℕ) :
    W r (shift e (up H) ∪ shift f (up H)) + W r (defect (up H) e f)
      + w r e * w r f * W r (up H) = (w r e + w r f) * W r (up H) := by
  have hsub : shift (e + f) (up H) ⊆ shift e (up H) ∩ shift f (up H) :=
    subset_inter (shift_mono_up le_self_add) (shift_mono_up le_add_self)
  have hinter : W r (shift e (up H) ∩ shift f (up H))
      = W r (shift (e + f) (up H)) + W r (defect (up H) e f) := by
    rw [defect, ← W_union_of_disjoint disjoint_sdiff_right, union_sdiff_cancel hsub]
  have h1 := W_union_add_inter (r := r) (shift e (up H)) (shift f (up H))
  rw [hinter, W_shift, W_shift, W_shift, w_add] at h1
  rw [add_mul, ← h1]
  ring
end Erdos274.ApexCharging
