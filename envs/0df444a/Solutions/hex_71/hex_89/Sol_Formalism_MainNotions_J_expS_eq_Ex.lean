-- Prove2me | solution 1 for Formalism.MainNotions.J.expS_eq_Ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:51:58.209212+00:00
-- url     : https://prove2.me/submissions/71cede74-5c5f-4de3-b50f-5b720fcb2dad

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Theorems.hex_bc.hex_70.Thm_Formalism_MainNotions_J_coeff_Ex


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
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
variable (p : ℕ) [Fact p.Prime]
namespace Formalism.MainNotions.J
theorem _root_.solution {ι : Type} {f : MvPowerSeries ι (K0 p)} (hf : constantCoeff f = 0) : expS p f = Ex f := by
  ext n
  rw [coeff_Ex hf]
  rfl
end Formalism.MainNotions.J
