-- Prove2me | solution 2 for Auto.aux_endpointWeight_formula
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T02:13:15.625208+00:00
-- url     : https://prove2.me/submissions/3df7f644-14b7-4e76-bb6b-53ea81e2eb18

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
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem solution : ∀ (n : ℕ) (i : Fin n),
    endpointWeight n i =
      2 ^ (n + 1 - (i.val + min (n - i.val) 2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro i
      rcases n with _ | _ | n
      · exact Fin.elim0 i
      · have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        simp [endpointWeight]
      · refine Fin.cases ?_ ?_ i
        · simp [endpointWeight]
        · intro j
          simp only [endpointWeight, Fin.cases_succ, Fin.val_succ]
          rw [ih (n + 1) (by omega) j]
          congr 1
          omega
