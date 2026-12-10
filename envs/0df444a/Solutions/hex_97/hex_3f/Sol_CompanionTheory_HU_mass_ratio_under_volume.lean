-- Prove2me | solution 1 for CompanionTheory.HU.mass_ratio_under_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:46:32.112486+00:00
-- url     : https://prove2.me/submissions/fd8db029-a0a1-478a-a1ef-d555fb300263

import Mathlib
import Definitions.hex_ff.hex_c9.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_UnitsAinf
import Definitions.hex_f6.hex_4c.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_ClassNumberMass
import Definitions.hex_7a.hex_ce.Def_CompanionTheory_AutomorphicTheory_SiegelUnitTheory_VolumeSignatureIndependent
import Theorems.hex_d6.hex_1d.Thm_CompanionTheory_HU_siegel_mass_rank_one
import Theorems.hex_52.hex_43.Thm_CompanionTheory_HU_hU_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.HU
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
namespace CompanionTheory.HU
theorem _root_.solution : ∀ D : D7, RT.MassRatioUnderVolume D := hU_of siegel_mass_rank_one
end CompanionTheory.HU
