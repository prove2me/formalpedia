-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_9df07bf0fcdb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:25:49.993607+00:00
-- url     : https://prove2.me/submissions/3870a89f-c1ef-40e2-9deb-5acf090fb45d

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris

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
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh.GaloisCommutant
theorem _root_.solution (g : GQ l) : Per6.σD g = galBdRField (Per6.toBot g) := rfl
end PositivityTheory.LocInh.GaloisCommutant
