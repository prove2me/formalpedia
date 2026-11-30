-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.example_error_at_three_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:55:46.099194+00:00
-- url     : https://prove2.me/submissions/8f80b5c4-49a6-4ff9-93fc-bb879503e085

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_b1.hex_e0.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsWeightedConditional
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_1c.hex_f4.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsGlobalForm
import Definitions.hex_e0.hex_1a.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_AbsorbLocalConditions
import Definitions.hex_6b.hex_b5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ErrSum
import Definitions.hex_91.hex_8e.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_UnipotentNumeric
import Definitions.hex_59.hex_d9.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_AbsorbLocalConditionsOfExact
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Theorems.hex_dd.hex_a9.Thm_Formalism_L2_Indef_Tree_example_aE_at_three_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (K)
variable {K} (v0 : InfinitePlace K) (Tw0 : Finset (HeightOneSpectrum (𝓞 K)))
namespace Formalism.L2.Indef.Tree
theorem _root_.solution : (exampleObject K v0 Tw0).errP () 3 = 2 := by
  unfold OnObj.errP
  rw [if_neg (show ¬((3 : ℕ) = (exampleObject K v0 Tw0).g1 ∨ (3 : ℕ) = (exampleObject K v0 Tw0).g2) from
      (by decide : ¬((3 : ℕ) = 5 ∨ (3 : ℕ) = 7))),
    if_neg (show (3 : ℕ) ∉ (exampleObject K v0 Tw0).sm from (by decide : (3 : ℕ) ∉ ({2} : Finset ℕ))),
    if_neg (show ¬((3 : ℕ) = (exampleObject K v0 Tw0).q1 ∨ (3 : ℕ) = (exampleObject K v0 Tw0).dd) from
      (by decide : ¬((3 : ℕ) = 11 ∨ (3 : ℕ) = 13)))]
  have hY3 : ((3 : ℕ) : ℝ) ≤ (exampleObject K v0 Tw0).Y := by
    show ((3 : ℕ) : ℝ) ≤ 1 * 3
    norm_num
  unfold errGood
  rw [if_pos hY3]
  have h := example_aE_at_three_eq_zero v0 Tw0
  unfold OnObj.aE at h
  rw [h]
  norm_num
end Formalism.L2.Indef.Tree
