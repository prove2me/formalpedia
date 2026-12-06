-- Prove2me | solution 1 for PositivityTheory.LocInh.fund_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:59.167484+00:00
-- url     : https://prove2.me/submissions/3c45940c-f22f-4600-b86b-e3129b961551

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
theorem _root_.solution {A B R E : Type} [CommRing A] [CommRing B] [CommRing R] [Field E]
    {f : A →+* B} {ι : B →+* E} {c : A →+* E} (hc : Fac ι f c) {i : A →+* R} {j : R →+* E}
    (hj : Function.Injective j) (e : ∀ x, c x = j (i x)) {a t y : A} {b : B} {z : R}
    (hz : ι b = j z) {m n : ℕ} (h : f a ^ m * f t ^ n * b = f y) :
    i y = i a ^ m * i t ^ n * z := by
  apply hj
  have h1 := congrArg ι h
  rw [map_mul, map_mul, map_pow, map_pow, hc, hc, hc, e, e, e, hz] at h1
  rw [← h1, map_mul, map_mul, map_pow, map_pow]
end PositivityTheory.LocInh
