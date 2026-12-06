-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__D_one_6e34c6ab4ed9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:04.774514+00:00
-- url     : https://prove2.me/submissions/922b4138-9961-4c4d-8d6b-1b41707d34d4

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_4a.hex_e5.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_one_aux_c1a7c84ea86f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (b : Per6.BdR l) : Per6.σD (1 : GQ l) b = b :=
  σD_one_aux b
end PositivityTheory.LocInh
