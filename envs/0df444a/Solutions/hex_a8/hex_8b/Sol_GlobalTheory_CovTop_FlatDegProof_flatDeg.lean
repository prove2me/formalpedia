-- Prove2me | solution 1 for GlobalTheory.CovTop.FlatDegProof.flatDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:18:19.059427+00:00
-- url     : https://prove2.me/submissions/b996d297-6051-4e55-ae7a-00d01a885237

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_c4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeFromPrismaticStatement
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_fe.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogPeriodEqKroneckerCharacterLogPeriodOfHostStatement
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatement
import Theorems.hex_70.hex_b5.Thm_GlobalTheory_CovTop_FlatDegProof_flatDegAt_of_st
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_d9.hex_1c.Thm_GlobalTheory_T_flat_degree_from_prismatic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.FlatDegProof
namespace GlobalTheory.CovTop.FlatDegProof
theorem _root_.solution : GlobalTheory.Published.ScholzeWeinsteinB → Hypotheses2 → FlatDeg := by
  intro hSW hP
  have hS : FlatDegreeSt := GlobalTheory.T.flat_degree_from_prismatic hSW hP hP.q2 hP.q3 hP.q4
  exact ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm CH _ _ =>
    ⟨0, le_rfl, 0, fun x hx _ ι p _ i _ Y hY => flatDegAt_of_st p i Y hY hS⟩⟩⟩
end GlobalTheory.CovTop.FlatDegProof
