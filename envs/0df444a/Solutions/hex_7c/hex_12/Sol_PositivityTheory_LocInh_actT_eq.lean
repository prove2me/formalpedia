-- Prove2me | solution 1 for PositivityTheory.LocInh.actT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:17:56.069281+00:00
-- url     : https://prove2.me/submissions/eebc6437-cd71-4c73-9355-4adddf00c320

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Theorems.hex_da.hex_90.Thm_PositivityTheory_LocInh_actC_eq
import Theorems.hex_c3.hex_d9.Thm_PositivityTheory_LocInh_galT_ext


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
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) (g : GQ l) (x : OCb l) : AI.actT g x = galT g x :=
  (galT_ext fun n y hy => by
    obtain ⟨y', h1, h2⟩ := AI.actT_coeff g x n y hy
    exact ⟨y', h1.trans (actC_eq AI g y), h2⟩).symm
end PositivityTheory.LocInh
