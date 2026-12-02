-- Prove2me | solution 1 for GlobalTheory.EtC.b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:43:02.970323+00:00
-- url     : https://prove2.me/submissions/162723a7-5579-4557-a679-a670cbfb52bb

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_a7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSurjectiveSectionOfSHStatement
import Definitions.hex_7b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianLocalRingAcyclicEverySheaf
import Theorems.hex_9a.hex_5e.Thm_GlobalTheory_EtC_heightFunctionalStatement_of_pairingProperties
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_T_exists_section_of_etale_surjective_of_SH
import Theorems.hex_92.hex_3b.Thm_GlobalTheory_T_positiveDegreeClasses_die_on_etaleCover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : B2 := heightFunctionalStatement_of_pairingProperties GlobalTheory.T.positiveDegreeClasses_die_on_etaleCover GlobalTheory.T.exists_section_of_etale_surjective_of_SH
end GlobalTheory.EtC
