-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechMapDeg_full_9d784ee30066
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:05:12.608323+00:00
-- url     : https://prove2.me/submissions/61ae24b4-caac-4075-914d-831d21fd981e

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_57.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechD_cechMap_6ce5ab914b62
import Theorems.hex_06.hex_92.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_locMap_mem_locPart_d31ae9fedaa6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace KHCechMapDeg
theorem _root_.solution : KH.CechMapDegStatement := by
  intro S _ K _ _ ι _ _ M _ _ _ _ N _ _ _ _ 𝓜 𝓝 g c n hg
  refine ⟨fun φ hφ => Submodule.mem_pi.mpr fun I _ => ?_, LinearMap.ext fun z => ?_⟩
  · exact KHTheoremS.locMap_mem_locPart hg (Submodule.mem_pi.mp hφ I (Set.mem_univ _))
  · exact KHTheoremS.cechD_cechMap g n z
end KHCechMapDeg
end GroundTheory.Heights₂.Heights.Kleiman
