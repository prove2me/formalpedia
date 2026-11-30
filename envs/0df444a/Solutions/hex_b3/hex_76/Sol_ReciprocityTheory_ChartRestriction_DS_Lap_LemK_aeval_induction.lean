-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:50:19.780132+00:00
-- url     : https://prove2.me/submissions/5fd25588-4a07-415e-8e46-b9b7d50051bc

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
theorem _root_.solution (A : Module.End ℂ X') (P : Module.End ℂ X' → Prop) (h1 : ∀ a : ℂ, P (a • 1))
    (hadd : ∀ S T, P S → P T → P (S + T)) (hmul : ∀ S, P S → P (S * A)) (p : ℂ[X]) :
    P (aeval A p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, Algebra.algebraMap_eq_smul_one]; exact h1 a
  | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact hmul _ h
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
