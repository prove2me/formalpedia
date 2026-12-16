-- Prove2me | solution 1 for GlobalTheory.T.surjectivity_from_all_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:59:12.735478+00:00
-- url     : https://prove2.me/submissions/9fa7ad82-5bd4-4682-b188-ddb5da6be9f8

import Mathlib
import Definitions.hex_d1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimates
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimatesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b4.hex_5b.Thm_GlobalTheory_BigOn_OntoPath_onto_path
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : RunsSt → RatSt → GeoSt → (AtRec fun _ _ _ _ _ _ O => GlobalTheory.TraceClassRank.RankAtPlaces O) → TwistSt → ShareSt → BadSt → ExpSt → PageSt → OntoX := by
  first | exact @GlobalTheory.BigOn.OntoPath.onto_path | exact GlobalTheory.BigOn.OntoPath.onto_path | (intros; apply GlobalTheory.BigOn.OntoPath.onto_path <;> assumption)
end _root_.GlobalTheory.T
