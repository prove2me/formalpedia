-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_mul_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:07.63914+00:00
-- url     : https://prove2.me/submissions/a326fd7d-7f36-4bd9-9276-96dc9c050ad3

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_b3.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aeval_induction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X' : Type*} [AddCommGroup X'] [Module ℂ X']
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {A B : Module.End ℂ X'} (h : A * B = B * A) (p : ℂ[X]) :
    aeval A p * B = B * aeval A p := by
  refine aeval_induction A (fun S => S * B = B * S) ?_ ?_ ?_ p
  · intro a; rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · intro S T hS hT; rw [add_mul, mul_add, hS, hT]
  · intro S hS; rw [mul_assoc, h, ← mul_assoc, hS, mul_assoc]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
