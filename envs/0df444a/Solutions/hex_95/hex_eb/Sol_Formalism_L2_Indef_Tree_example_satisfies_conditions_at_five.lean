-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.example_satisfies_conditions_at_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:58.652745+00:00
-- url     : https://prove2.me/submissions/d8dae39f-5e7e-46c1-9f16-8d09325fa030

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
import Theorems.hex_db.hex_26.Thm_Formalism_L2_Indef_Tree_on_built
import Theorems.hex_c2.hex_64.Thm_Formalism_L2_Indef_Tree_example_mackey_condition
import Theorems.hex_ac.hex_59.Thm_Formalism_L2_Indef_Tree_example_sup_condition
import Theorems.hex_58.hex_14.Thm_Formalism_L2_Indef_Tree_example_projection_condition
import Theorems.hex_7b.hex_36.Thm_Formalism_L2_Indef_Tree_example_coordinate_compatibility
import Theorems.hex_91.hex_29.Thm_Formalism_L2_Indef_Tree_example_row_rank_condition
import Theorems.hex_82.hex_ca.Thm_Formalism_L2_Indef_Tree_example_span_condition
import Theorems.hex_de.hex_77.Thm_Formalism_L2_Indef_Tree_example_stable_lattice_condition
import Theorems.hex_0a.hex_29.Thm_Formalism_L2_Indef_Tree_example_theorem_zero_condition
import Theorems.hex_c2.hex_7c.Thm_Formalism_L2_Indef_Tree_example_lattice_condition
import Theorems.hex_9b.hex_3b.Thm_Formalism_L2_Indef_Tree_example_rank_condition
import Theorems.hex_fe.hex_b8.Thm_Formalism_L2_Indef_Tree_example_identity_condition
import Theorems.hex_04.hex_a7.Thm_Formalism_L2_Indef_Tree_example_second_twist_condition
import Theorems.hex_7c.hex_f3.Thm_Formalism_L2_Indef_Tree_example_first_twist_condition
import Theorems.hex_d8.hex_61.Thm_Formalism_L2_Indef_Tree_example_share_condition
import Theorems.hex_2a.hex_4a.Thm_Formalism_L2_Indef_Tree_example_index_condition
import Theorems.hex_b2.hex_33.Thm_Formalism_L2_Indef_Tree_example_bad_share_condition
import Theorems.hex_5e.hex_5d.Thm_Formalism_L2_Indef_Tree_example_unipotent_condition
import Theorems.hex_33.hex_86.Thm_Formalism_L2_Indef_Tree_example_numerical_condition
import Theorems.hex_73.hex_2e.Thm_P2M_Formalism_L2_Indef_Tree_example_size_condition__be567d152dea
import Theorems.hex_a4.hex_f0.Thm_Formalism_L2_Indef_Tree_example_size_condition
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Indef_Tree_example_bad_primes_condition
import Theorems.hex_bc.hex_57.Thm_Formalism_L2_Indef_Tree_example_j_sum_condition
import Theorems.hex_32.hex_08.Thm_Formalism_L2_Indef_Tree_example_j_exponent_condition
import Theorems.hex_1e.hex_9c.Thm_Formalism_L2_Indef_Tree_example_error_constant_matches
import Theorems.hex_f9.hex_11.Thm_Formalism_L2_Indef_Tree_example_good_depth_condition
import Theorems.hex_5d.hex_b7.Thm_Formalism_L2_Indef_Tree_example_ramified_depth_condition
import Theorems.hex_bf.hex_3b.Thm_Formalism_L2_Indef_Tree_example_depth_two_condition
import Theorems.hex_d8.hex_ca.Thm_Formalism_L2_Indef_Tree_example_level_depth_condition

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
variable (h3 : ∀ w ∈ Tw0, plc w = 3)
include h3
omit h3
variable (h5 : ∀ w ∈ Tw0, plc w = 5)
include h5
namespace Formalism.L2.Indef.Tree
theorem _root_.solution :
    ({ exampleIndefiniteData K v0 Tw0 0 with err0 := (exampleObject K v0 Tw0).errOn } : IndefData (exampleDf K v0)).ON
      (exampleConstants K v0 1 (exampleC.CE * (exampleObject K v0 Tw0).E1u)) := by
  exact on_built (exampleConstants K v0 1 (exampleC.CE * (exampleObject K v0 Tw0).E1u)) (exampleObject K v0 Tw0) exampleC.CE (example_row_rank_condition v0 Tw0)
    (example_mackey_condition v0 Tw0) (example_sup_condition v0 Tw0) (example_projection_condition v0 Tw0) (example_coordinate_compatibility v0 Tw0) (example_span_condition v0 Tw0) (example_stable_lattice_condition v0 Tw0)
    (example_theorem_zero_condition v0 Tw0) (example_lattice_condition v0 Tw0) (example_rank_condition v0 Tw0) (example_identity_condition v0 Tw0) (example_second_twist_condition v0 Tw0) (example_first_twist_condition v0 Tw0)
    (example_share_condition v0 Tw0) (example_index_condition v0 Tw0) (example_bad_share_condition v0 Tw0) (example_unipotent_condition v0 Tw0)
    (example_good_depth_condition v0 Tw0 h5 1 _) (example_ramified_depth_condition v0 Tw0 h5 1 _) (example_depth_two_condition v0 Tw0 h5 1 _)
    (example_level_depth_condition v0 Tw0 h5 1 _) (example_numerical_condition v0 Tw0) (example_size_condition₂ v0 Tw0) (example_size_condition v0 Tw0) (example_bad_primes_condition v0 Tw0)
    (example_j_sum_condition v0 Tw0) (example_j_exponent_condition v0 Tw0 1 _) le_rfl (example_error_constant_matches v0 Tw0 1)
end Formalism.L2.Indef.Tree
