-- Prove2me | solution 1 for Auto.endpointEnergy_eq_zero_of_component_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:11:07.165241+00:00
-- url     : https://prove2.me/submissions/4e0da0af-354c-4ab9-a3eb-0879904a9dc6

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
public import Theorems.hex_d5.hex_e2.Thm_Auto_twistedAverageAtScale_eq_zero_of_component_eq_zero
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
theorem _root_.solution {n : ℕ}
    (J : ℕ) (t : Fin (J + 1) → ℝ) (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℝ) (i : Fin n) (hfi : f i = 0) :
    endpointEnergy J t χ f = 0 := by
  unfold endpointEnergy
  apply Finset.sum_eq_zero
  intro j _
  simp [twistedAverageAtScale_eq_zero_of_component_eq_zero _ _ f i hfi]
end Auto
