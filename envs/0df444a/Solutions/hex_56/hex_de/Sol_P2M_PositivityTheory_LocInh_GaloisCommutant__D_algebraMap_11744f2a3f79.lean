-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_GaloisCommutant__D_algebraMap_11744f2a3f79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:39:55.747732+00:00
-- url     : https://prove2.me/submissions/4a257da1-c94e-4486-9101-f4ab5f50d164

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_57.hex_63.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_eq_9df07bf0fcdb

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
theorem _root_.solution (g : GQ l) (y : Per6.BdRp l) :
    Per6.σD g (algebraMap (Per6.BdRp l) (Per6.BdR l) y) =
      algebraMap (Per6.BdRp l) (Per6.BdR l) (Per6.toBot g • y) := by
  rw [σD_eq, galBdRField_algebraMap]
end PositivityTheory.LocInh.GaloisCommutant
