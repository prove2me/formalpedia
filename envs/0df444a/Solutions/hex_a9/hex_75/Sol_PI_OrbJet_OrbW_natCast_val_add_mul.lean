-- Prove2me | solution 1 for PI.OrbJet.OrbW.natCast_val_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:55.246917+00:00
-- url     : https://prove2.me/submissions/b7cd4ee2-f33c-40a9-8f6b-d864dd4ce4ee

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet
namespace PI.OrbJet.OrbW
theorem _root_.solution (n : ℕ) [NeZero n] (s : ZMod n) (e : ℕ) :
    ((s.val + e * (n - 1) : ℕ) : ZMod n) = s - e := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one,
    ZMod.natCast_zmod_val]
  ring
end PI.OrbJet.OrbW
