-- Prove2me | solution 1 for Auto.ct_endpointEnergy_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:24:09.105345+00:00
-- url     : https://prove2.me/submissions/ea227b01-5e45-45b0-b728-056ed145d28b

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
public import Theorems.hex_14.hex_45.Thm_Auto_ct_twistedAverageAtScale_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n J : ℕ} (t : Fin (J + 1) → ℝ)
    (ht : ∀ j, 0 < t j)
    (f : Fin n → Auto.ctRealVector n → ℝ) :
    Auto.ctEndpointEnergy J t
      Auto.ctUnitIntervalKernel f =
      endpointEnergy J t unitIntervalKernel f := by
  unfold Auto.ctEndpointEnergy endpointEnergy
  apply Finset.sum_congr rfl
  intro j _
  rw [ct_twistedAverageAtScale_eq (t j.succ) (ht j.succ),
    ct_twistedAverageAtScale_eq (t j.castSucc) (ht j.castSucc)]
end Auto
