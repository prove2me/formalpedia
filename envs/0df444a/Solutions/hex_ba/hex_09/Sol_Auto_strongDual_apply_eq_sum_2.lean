-- Prove2me | solution 2 for Auto.strongDual_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:02:22.190152+00:00
-- url     : https://prove2.me/submissions/e5b0cd65-c9f7-473e-bcb3-7fbd68d0902a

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
theorem _root_.solution {n : ℕ} (f : StrongDual ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have hx : (∑ i, Pi.single i (x i)) = x :=
    LinearMap.sum_single_apply (fun _ : Fin n ↦ ℝ) x
  calc
    f x = f (∑ i, Pi.single i (x i)) := by rw [hx]
    _ = ∑ i, f (Pi.single i (x i)) := by rw [map_sum]
    _ = ∑ i, f (x i • Pi.single i 1) := by
      congr with i
      simp [← Pi.single_smul]
    _ = ∑ i, x i * f (Pi.single i 1) := by
      simp
    _ = ∑ i, f (Pi.single i 1) * x i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
end Auto
