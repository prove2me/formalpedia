-- Prove2me | solution 1 for Formalism.MainNotions.J.lg_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:30:26.615061+00:00
-- url     : https://prove2.me/submissions/232d4538-e0bd-4b99-82e1-76cae4f82f12

import Definitions.hex_4a.hex_25.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSt
import Definitions.hex_01.hex_ac.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSu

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
open MvPowerSeries Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
namespace Formalism.MainNotions.J
theorem _root_.solution (hex : PowerSeries.constantCoeff g.ex = 0) (hinv : PowerSeries.subst g.ex g.l = PowerSeries.X)
    {x : MvPowerSeries σ ℂ_[p]} (hx : constantCoeff x = 0) : g.lg (g.pt x) = x := by
  have hax : PowerSeries.HasSubst x := PowerSeries.HasSubst.of_constantCoeff_zero hx
  have hae : PowerSeries.HasSubst g.ex := PowerSeries.HasSubst.of_constantCoeff_zero' hex
  unfold G1.lg G1.pt
  rw [← PowerSeries.subst_comp_subst_apply hae hax, hinv, PowerSeries.subst_X hax]
end Formalism.MainNotions.J
