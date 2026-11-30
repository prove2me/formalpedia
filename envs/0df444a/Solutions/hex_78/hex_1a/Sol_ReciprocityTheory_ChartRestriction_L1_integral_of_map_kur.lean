-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.integral_of_map_kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:06:39.775126+00:00
-- url     : https://prove2.me/submissions/83acb8bc-c755-4415-98d1-a8110df27038

import Mathlib
import Definitions.hex_de.hex_ef.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KmuInclDenseRange
import Definitions.hex_0b.hex_c2.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TchOfIntegral
import Definitions.hex_2f.hex_4a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_SemilinNormPowSubPow
import Definitions.hex_c8.hex_21.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormSqrtNegPowPrimeSqSub
import Definitions.hex_5c.hex_16.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonH
import Definitions.hex_bc.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgMulN
import Definitions.hex_53.hex_b8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgFinA
import Definitions.hex_26.hex_c8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ShortWIntModel
import Definitions.hex_97.hex_80.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_EndIntegral
import Definitions.hex_ac.hex_12.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgLevel
import Definitions.hex_1a.hex_b2.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgClose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {l : ℕ} [Fact l.Prime] {f : PowerSeries (MaximalUnramifiedExtension l)}
    (h : IntegralPS (PowerSeries.map (MaximalUnramifiedExtension l).subtype f)) : IntegralPS f := fun n => by
  have := h n
  rw [PowerSeries.coeff_map] at this
  exact this
end ReciprocityTheory.ChartRestriction.L1
