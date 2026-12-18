-- Prove2me | solution 1 for GlobalTheory.T.flat_degree_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T07:20:53.783273+00:00
-- url     : https://prove2.me/submissions/cc51ef6b-15be-4bf4-9219-13300a1e1421

import Mathlib
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatement
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_31.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a8.hex_8b.Thm_GlobalTheory_CovTop_FlatDegProof_flatDeg
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.ScholzeWeinsteinB → Hypotheses2 → FlatDeg := by
  first | exact @GlobalTheory.CovTop.FlatDegProof.flatDeg | exact GlobalTheory.CovTop.FlatDegProof.flatDeg | (intros; apply GlobalTheory.CovTop.FlatDegProof.flatDeg <;> assumption)
end _root_.GlobalTheory.T
