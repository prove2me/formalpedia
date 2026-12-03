-- Prove2me | solution 2 for PI.VolStabS.mem_O_iO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:43.762705+00:00
-- url     : https://prove2.me/submissions/587dae2b-ad0b-4c0b-9fe8-75aa5ec0f4d5

import Mathlib
import Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
import Definitions.hex_a5.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
import Theorems.hex_2c.hex_2e.Thm_PI_VolStabS_v_iO_le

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
theorem _root_.solution (a : 𝓞 F) : iO v a ∈ v.adicCompletionIntegers F := by
  exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr (v_iO_le v a)
end PI.VolStabS
