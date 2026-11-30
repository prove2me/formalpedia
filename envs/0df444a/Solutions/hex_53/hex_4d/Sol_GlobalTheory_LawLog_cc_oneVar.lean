-- Prove2me | solution 1 for GlobalTheory.LawLog.cc_oneVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:30:39.585053+00:00
-- url     : https://prove2.me/submissions/923d916b-d2f4-4664-8e81-c821fe0cf93c

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.LawLog
theorem _root_.solution (q : Fin 1 × Fin d) : constantCoeff (oneVar k d q) = 0 := by simp [oneVar]
end GlobalTheory.LawLog
