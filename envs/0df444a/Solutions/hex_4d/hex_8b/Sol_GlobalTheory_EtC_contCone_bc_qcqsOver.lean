-- Prove2me | solution 1 for GlobalTheory.EtC.contCone_bc_qcqsOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:29:03.864893+00:00
-- url     : https://prove2.me/submissions/cac2f83b-3660-450c-85e5-fe51875ff4e3

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_2a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContConeOfQcqsAffineStatement
import Definitions.hex_16.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousBaseChangeOfLevelsStatement
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfEtaleCohomologyEquivalenceDiagram
import Definitions.hex_17.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackSchBc
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicProperties
import Definitions.hex_c1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitarySheafContinuousBaseChangeLevelwiseQcqs
import Theorems.hex_c5.hex_cc.Thm_GlobalTheory_EtC_contCone_bc_sch_qcqs
import Theorems.hex_92.hex_63.Thm_GlobalTheory_T_cohomologyContinuous_base_change_of_levels


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (S : Scheme.{0}) (E : Spc) (p : E ⟶ sch.obj S), QcqsOver p → (∀ (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G), IsLimit c → (∀ i, IsAffine (G.obj i).left) → ContCone R F ((bc p).mapCone c)) := by
  intro R _ F hF S E p hp I _ _ G c hc hG
  refine GlobalTheory.T.cohomologyContinuous_base_change_of_levels R F S E p I G c ?_
  intro k
  obtain ⟨X, r, e, hqc, hqs, he⟩ := hp k
  exact ⟨X, r, e, he, contCone_bc_sch_qcqs R F hF S X r hqc hqs I G c hc hG⟩
end GlobalTheory.EtC
