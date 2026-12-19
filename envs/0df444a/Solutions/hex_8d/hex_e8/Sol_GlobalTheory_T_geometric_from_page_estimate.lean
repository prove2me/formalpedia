-- Prove2me | solution 1 for GlobalTheory.T.geometric_from_page_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:22:37.48165+00:00
-- url     : https://prove2.me/submissions/ce5708d1-075e-4b8b-bc50-4f741569837a

import Mathlib
import Definitions.hex_3f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFromPageEstimate
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_9a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFromPageEstimateStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_86.hex_f0.Thm_GlobalTheory_BigOn_geoSt_of_pageSt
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
theorem _root_.solution : PageSt → GeoSt := by
  first | exact @GlobalTheory.BigOn.geoSt_of_pageSt | exact GlobalTheory.BigOn.geoSt_of_pageSt | (intros; apply GlobalTheory.BigOn.geoSt_of_pageSt <;> assumption)
end _root_.GlobalTheory.T
