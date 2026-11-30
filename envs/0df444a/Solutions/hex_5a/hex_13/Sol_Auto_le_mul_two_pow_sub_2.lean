-- Prove2me | solution 2 for Auto.le_mul_two_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:05:49.555148+00:00
-- url     : https://prove2.me/submissions/edacd7a0-7a19-4cad-a283-9e31ebc169c0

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
theorem _root_.solution (k d : ℕ) (hk : 1 ≤ k) :
    k + d ≤ k * 2 ^ d := by
  induction d with
  | zero => simp
  | succ d hd =>
    rw [pow_succ]
    have hpos : 1 ≤ k * 2 ^ d := by
      exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    calc
      k + (d + 1) = (k + d) + 1 := by omega
      _ ≤ k * 2 ^ d + 1 := Nat.succ_le_succ hd
      _ ≤ (k * 2 ^ d) * 2 := by omega
      _ = k * (2 ^ d * 2) := by ring
end Auto
