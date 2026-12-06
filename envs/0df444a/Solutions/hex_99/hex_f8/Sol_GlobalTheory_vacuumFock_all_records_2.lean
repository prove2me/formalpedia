-- Prove2me | solution 2 for GlobalTheory.vacuumFock_all_records
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:38:57.536039+00:00
-- url     : https://prove2.me/submissions/42d033a9-af9b-4820-91a9-1ec29d66a691

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_bd.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockFromSquareIntegrabilityStatement
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuumIsometryOfSkeletonDatum
import Theorems.hex_d8.hex_fa.Thm_GlobalTheory_T_fockVectors_overVacuum_isometry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.VacuumFock D := GlobalTheory.T.fockVectors_overVacuum_isometry
end GlobalTheory
