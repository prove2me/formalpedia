-- Prove2me | solution 1 for Auto.aux_endpointWeight_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:12:40.860806+00:00
-- url     : https://prove2.me/submissions/17ec18b1-f7e7-4a30-b693-5a9932b9508f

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
theorem _root_.solution : ∀ (n : ℕ) (i : Fin n),
    endpointWeight n i =
      2 ^ (n + 1 - (i.val + min (n - i.val) 2)) := by
  intro n i
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      cases n with
      | zero =>
        exact Fin.eq_zero i ▸ by norm_num [endpointWeight]
      | succ m =>
        refine Fin.cases ?_ ?_ i
        · simp [endpointWeight]
        · intro j
          simp only [endpointWeight, Fin.cases_succ]
          have hrec := ih (m + 1) (by omega) j
          rw [hrec]
          congr 1
          simp only [Fin.val_succ]
          omega
end Auto
