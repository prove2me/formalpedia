-- Prove2me | solution 2 for PI.VolStabS.red_iO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:54.00463+00:00
-- url     : https://prove2.me/submissions/e6acb6bc-bc35-4244-bdb1-5e2f68c597b3

import Mathlib
import Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
import Definitions.hex_a5.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
import Theorems.hex_94.hex_50.Thm_PI_VolStabS_red_eq_mk_iff
import Theorems.hex_52.hex_b6.Thm_PI_VolStabS_mem_O_iO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace PI.VolStabS
theorem _root_.solution (a : 𝓞 F) : red v (iO v a) = Ideal.Quotient.mk _ a := by
  refine (red_eq_mk_iff v (mem_O_iO v a) a).mpr ?_
  rw [sub_self, map_zero]
  exact zero_lt_one
end PI.VolStabS
