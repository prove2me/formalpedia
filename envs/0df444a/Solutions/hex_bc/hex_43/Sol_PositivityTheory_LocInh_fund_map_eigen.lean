-- Prove2me | solution 1 for PositivityTheory.LocInh.fund_map_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:59:34.429993+00:00
-- url     : https://prove2.me/submissions/fb23444d-a679-4482-a0d6-07ed098265a5

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero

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
namespace PositivityTheory.LocInh
theorem _root_.solution {A C : Type} [CommRing A] [CommRing C] {k : A →+* C} {G : C →+* C}
    {g : A →+* A} (hG : ∀ x, G (k x) = k (g x)) {p n : ℕ} {y : A} (h : g y = (p : A) ^ n * y) :
    G (k y) = (p : C) ^ n * k y := by
  rw [hG, h, map_mul, map_pow, map_natCast]
end PositivityTheory.LocInh
