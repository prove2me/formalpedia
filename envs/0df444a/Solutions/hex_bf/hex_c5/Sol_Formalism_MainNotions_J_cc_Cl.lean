-- Prove2me | solution 1 for Formalism.MainNotions.J.cc_Cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:59:02.130939+00:00
-- url     : https://prove2.me/submissions/e958d741-30b0-4132-8c00-3ed12eb8dec1

import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Theorems.hex_e5.hex_02.Thm_Formalism_MainNotions_J_cc_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
namespace Formalism.MainNotions.J
theorem _root_.solution (ep : ℂ_[p]) : PowerSeries.constantCoeff (PowerSeries.C ep * g.l) = 0 := by
  rw [map_mul, cc_l g, mul_zero]
end Formalism.MainNotions.J
