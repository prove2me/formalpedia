-- Prove2me | solution 1 for Auto.aux_rv_norm_complexComponentPhase
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T02:13:08.436941+00:00
-- url     : https://prove2.me/submissions/23f97170-6708-4d79-a9bd-581cbb4d4430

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

theorem solution {n : ℕ} (ε : Fin n → Fin 2) :
    ‖aux_rv_complexComponentPhase ε‖ = 1 := by
  unfold aux_rv_complexComponentPhase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> simp
