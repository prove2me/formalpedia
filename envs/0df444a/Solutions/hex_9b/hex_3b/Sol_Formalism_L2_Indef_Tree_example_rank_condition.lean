-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.example_rank_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T18:13:37.926988+00:00
-- url     : https://prove2.me/submissions/1f2abb8a-148f-457e-a4ed-05c3a28f1cd8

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
import Theorems.hex_a0.hex_c0.Thm_Formalism_L2_Indef_Tree_stdLat_isLatIn
import Theorems.hex_1a.hex_8e.Thm_P2M_Formalism_L2_Indef_Tree_map_id__e509ab30fe6d
import Theorems.hex_fe.hex_8b.Thm_Formalism_L2_Indef_Tree_example_Zg_eq_top
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key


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
theorem _root_.solution : LeafRankJ (exampleObject K v0 Tw0) := by
  have key : ∀ (v : HeightOneSpectrum (𝓞 K)) (j : Unit),
      IsLatIn ((exampleObject K v0 Tw0).Zg j) (((exampleObject K v0 Tw0).Th0 v j).map (((exampleObject K v0 Tw0).e j).restrictScalars (𝓞 K))) ∧
      IsLatIn ((exampleObject K v0 Tw0).Zg j) ((exampleObject K v0 Tw0).eJ v j) ∧ (exampleObject K v0 Tw0).Th0 v j ≤ (exampleObject K v0 Tw0).ThJ v j := by
    intro v j
    rw [example_Zg_eq_top,
      show ((exampleObject K v0 Tw0).Th0 v j).map (((exampleObject K v0 Tw0).e j).restrictScalars (𝓞 K)) = stdLat K 1 from map_id' K _,
      show (exampleObject K v0 Tw0).eJ v j = stdLat K 1 from map_id' K _]
    exact ⟨stdLat_isLatIn K 1, stdLat_isLatIn K 1, le_rfl⟩
  intro w _
  exact ⟨key w, key (conjPl w)⟩
end Formalism.L2.Indef.Tree
