-- Prove2me | solution 1 for Auto.mem_convexHull_perm_of_upper_subset_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:05:59.029079+00:00
-- url     : https://prove2.me/submissions/f4f7e74a-e043-48e7-a19b-199f3b8297c4

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_54.hex_6a.Thm_Auto_mem_convexHull_perm_of_forall_dot_le
public import Theorems.hex_db.hex_1d.Thm_Auto_exists_perm_dot_le_of_upper_subset_bounds
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (b x : Fin n → ℝ)
    (hsum : ∑ i, x i = ∑ i, b i)
    (hupper : ∀ I : Finset (Fin n),
      ∑ i ∈ I, x i ≤ prefixSum b I.card (by simpa using Finset.card_le_univ I)) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ fun i ↦ b (σ i)) :=
  mem_convexHull_perm_of_forall_dot_le b x
    (exists_perm_dot_le_of_upper_subset_bounds b x hsum hupper)
end Auto
