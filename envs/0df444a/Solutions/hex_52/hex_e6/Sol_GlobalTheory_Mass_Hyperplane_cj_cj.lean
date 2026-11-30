-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.cj_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:05:22.895641+00:00
-- url     : https://prove2.me/submissions/d0321302-9612-4f88-b221-d01146e0104a

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_a2.hex_31.Thm_GlobalTheory_Mass_Hyperplane_cj_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution (s : 𝓞 K) : cj K (cj K s) = s := by
  apply RingOfIntegers.coe_injective
  rw [cj_coe, cj_coe, star_star]
end GlobalTheory.Mass.Hyperplane
