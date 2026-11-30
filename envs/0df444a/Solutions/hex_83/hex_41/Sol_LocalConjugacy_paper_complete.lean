-- Prove2me | solution 1 for LocalConjugacy.paper_complete
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T18:27:18.021557+00:00
-- url     : https://prove2.me/submissions/92894243-69a0-4ac2-9a20-b9752f0df16b

import Definitions.hex_9a.hex_ed.Def_LocalConjugacy_Groups
import Definitions.hex_f8.hex_a3.Def_LocalConjugacy_Cohomology
import Definitions.hex_47.hex_bf.Def_LocalConjugacy_Examples
import Definitions.hex_64.hex_bc.Def_LocalConjugacy_Proof_Definitions
import Definitions.hex_49.hex_04.Def_LocalConjugacy_Proof_Bridges
import Definitions.hex_e2.hex_f6.Def_LocalConjugacy_Proof_Counterexamples_Heisenberg
import Definitions.hex_23.hex_a6.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergStructure
import Definitions.hex_e1.hex_0d.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergSupersolvable
import Definitions.hex_15.hex_fc.Def_LocalConjugacy_Proof_ConcreteGroups
import Definitions.hex_e5.hex_cc.Def_LocalConjugacy_Targets
import Definitions.hex_bd.hex_e8.Def_LocalConjugacy_Proof_Compactness
import Definitions.hex_9b.hex_c3.Def_LocalConjugacy_Proof_ProfiniteSylow
import Definitions.hex_00.hex_4d.Def_LocalConjugacy_Proof_StructuralImages
import Definitions.hex_dd.hex_91.Def_LocalConjugacy_Proof_FiniteAbelianCohomology
import Definitions.hex_d4.hex_ca.Def_LocalConjugacy_Proof_AbelianComplement
import Definitions.hex_49.hex_2f.Def_LocalConjugacy_Proof_QuotientReduction
import Definitions.hex_f4.hex_48.Def_LocalConjugacy_Proof_Cohomology
import Definitions.hex_16.hex_76.Def_LocalConjugacy_Proof_InvariantRestriction
import Definitions.hex_5c.hex_d7.Def_LocalConjugacy_Proof_CocycleActions
import Definitions.hex_2e.hex_5c.Def_LocalConjugacy_Proof_CoprimeCohomology
import Definitions.hex_ed.hex_3a.Def_LocalConjugacy_Proof_CocycleDescent
import Definitions.hex_e1.hex_34.Def_LocalConjugacy_Proof_CocycleZorn
import Definitions.hex_7e.hex_49.Def_LocalConjugacy_Proof_CocycleProducts
import Definitions.hex_da.hex_c9.Def_LocalConjugacy_Proof_FiniteCoefficientSubgroup
import Definitions.hex_70.hex_36.Def_LocalConjugacy_Proof_CocycleInvarianceSubgroup
import Definitions.hex_c7.hex_14.Def_LocalConjugacy_Proof_CocycleInjectivity
import Definitions.hex_61.hex_1e.Def_LocalConjugacy_Proof_CocycleRebase
import Definitions.hex_b3.hex_f6.Def_LocalConjugacy_Proof_FiniteHall
import Definitions.hex_b4.hex_0a.Def_LocalConjugacy_Proof_SupersolvableStructure
import Definitions.hex_a7.hex_c6.Def_LocalConjugacy_Proof_ProfiniteHall
import Definitions.hex_b5.hex_4c.Def_LocalConjugacy_Proof_ActionProductTopology
import Definitions.hex_8f.hex_ae.Def_LocalConjugacy_Proof_HallCohomology
import Definitions.hex_62.hex_33.Def_LocalConjugacy_Proof_SupersolvableRestriction
import Definitions.hex_ed.hex_93.Def_LocalConjugacy_Proof_NilpotentCoefficients
import Definitions.hex_29.hex_19.Def_LocalConjugacy_Proof_NonabelianComplement
import Definitions.hex_3a.hex_b4.Def_LocalConjugacy_Proof_ComplementSupersolvable
import Definitions.hex_1f.hex_dc.Def_LocalConjugacy_Proof_Counterexamples_Quaternion
import Definitions.hex_a8.hex_de.Def_LocalConjugacy_Proof_QuaternionCohomology
import Definitions.hex_0a.hex_a4.Def_LocalConjugacy_Proof_QuaternionMatrices
import Definitions.hex_e9.hex_b2.Def_LocalConjugacy_Proof_QuaternionAction
import Definitions.hex_6e.hex_e8.Def_LocalConjugacy_Proof_QuaternionComplements
import Theorems.hex_5a.hex_22.Thm_LocalConjugacy_corollary_1_3
import Theorems.hex_35.hex_0c.Thm_LocalConjugacy_corollary_1_4
import Theorems.hex_ea.hex_50.Thm_LocalConjugacy_counterexample_heisenberg
import Theorems.hex_c3.hex_e6.Thm_LocalConjugacy_counterexample_quaternion
import Theorems.hex_30.hex_bd.Thm_LocalConjugacy_lemma_1_2
import Theorems.hex_3a.hex_4a.Thm_LocalConjugacy_proposition_2_1
import Theorems.hex_df.hex_92.Thm_LocalConjugacy_proposition_2_2
import Theorems.hex_7d.hex_b8.Thm_LocalConjugacy_proposition_2_3
import Theorems.hex_94.hex_59.Thm_LocalConjugacy_proposition_3_1
import Theorems.hex_9d.hex_f6.Thm_LocalConjugacy_proposition_3_2
import Theorems.hex_f1.hex_f6.Thm_LocalConjugacy_proposition_4_1
import Theorems.hex_3f.hex_56.Thm_LocalConjugacy_proposition_4_2
import Theorems.hex_5e.hex_33.Thm_LocalConjugacy_theorem_1_1

/-! Kernel-checked proof and its local helpers, retaining their original scopes. -/

section


/-!
The complete ResearchPaper goal. Every field is one independently quantified
statement from the draft. The combined proof has no additional hypotheses and
uses the thirteen separately proved milestones, including both counterexamples.
-/
universe u v

/-- All numbered results and both counterexamples, exactly as submitted in the draft. -/
private theorem LocalConjugacy.paper_complete_preparedProof : LocalConjugacy.PaperResults.{u, v} where
  theorem_1_1 := @LocalConjugacy.theorem_1_1
  lemma_1_2 := @LocalConjugacy.lemma_1_2
  corollary_1_3 := @LocalConjugacy.corollary_1_3
  corollary_1_4 := @LocalConjugacy.corollary_1_4
  proposition_2_1 := @LocalConjugacy.proposition_2_1
  proposition_2_2 := @LocalConjugacy.proposition_2_2
  proposition_2_3 := @LocalConjugacy.proposition_2_3
  proposition_3_1 := @LocalConjugacy.proposition_3_1
  proposition_3_2 := @LocalConjugacy.proposition_3_2
  proposition_4_1 := @LocalConjugacy.proposition_4_1
  proposition_4_2 := @LocalConjugacy.proposition_4_2
  counterexample_quaternion := @LocalConjugacy.counterexample_quaternion
  counterexample_heisenberg := @LocalConjugacy.counterexample_heisenberg

end

universe u v

theorem solution :
LocalConjugacy.PaperResults.{u, v} :=
  @LocalConjugacy.paper_complete_preparedProof
