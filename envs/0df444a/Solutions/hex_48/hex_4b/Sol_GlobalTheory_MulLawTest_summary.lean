-- Prove2me | solution 1 for GlobalTheory.MulLawTest.summary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:59.112664+00:00
-- url     : https://prove2.me/submissions/a4d3c4d8-145d-47d7-83de-b7054dc56475

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsOfH0EqOneClosedFields
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Theorems.hex_2b.hex_ab.Thm_GlobalTheory_MulLawTest_kerPow
import Theorems.hex_bf.hex_d1.Thm_GlobalTheory_MulLawTest_mulPull
import Theorems.hex_95.hex_8a.Thm_GlobalTheory_MulLawTest_mulN
import Theorems.hex_5e.hex_4c.Thm_GlobalTheory_MulLawTest_separates
import Theorems.hex_26.hex_ff.Thm_GlobalTheory_MulLawTest_mulA_two_ne_id
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_AbLaw_FromCube_kerPow
import Theorems.hex_9c.hex_d8.Thm_GlobalTheory_AbLaw_FromCube_mulPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MulLawTest
namespace GlobalTheory.MulLawTest
theorem _root_.solution : KerPowSt ∧ MulPullSt ∧ MulNSt ∧
    (∃ (P : PolAV (Spec (CommRingCat.of ℂ))) (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ P.A),
      InK P 2 x ∧ ¬ InK P 1 x ∧ ¬ InK P 3 x) ∧
    ∃ P : PolAV (Spec (CommRingCat.of ℂ)), mulA P.A 2 ≠ 𝟙 P.A :=
  ⟨kerPow, mulPull, mulN, separates, mulA_two_ne_id⟩
end GlobalTheory.MulLawTest
