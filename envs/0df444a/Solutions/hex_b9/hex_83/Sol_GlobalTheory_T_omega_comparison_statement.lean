-- Prove2me | solution 1 for GlobalTheory.T.omega_comparison_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T07:06:28.437482+00:00
-- url     : https://prove2.me/submissions/e716ccad-881a-46fe-90e7-4020c35d2c67

import Mathlib
import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonStatement
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonStatementStatement
import Theorems.hex_e6.hex_7c.Thm_GlobalTheory_OmCmpProof_om_cmp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OmCmp := by
  first | exact @GlobalTheory.OmCmpProof.om_cmp | exact GlobalTheory.OmCmpProof.om_cmp | (intros; apply GlobalTheory.OmCmpProof.om_cmp <;> assumption)
end _root_.GlobalTheory.T
