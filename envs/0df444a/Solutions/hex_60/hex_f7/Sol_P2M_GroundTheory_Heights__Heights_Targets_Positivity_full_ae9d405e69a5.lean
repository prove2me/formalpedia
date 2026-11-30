-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_Positivity_full_ae9d405e69a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:44:54.588786+00:00
-- url     : https://prove2.me/submissions/fe6254c6-cd2a-4956-ac09-d853e910654a

import Mathlib
import Definitions.hex_92.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDimBound
import Definitions.hex_83.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartFiniteIrrel
import Definitions.hex_ea.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreComponent
import Definitions.hex_63.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreDivisor
import Definitions.hex_f6.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Positivity
import Definitions.hex_51.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreAssembly
import Theorems.hex_c8.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreComponent_full_e75aacada896
import Theorems.hex_b6.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreDivisor_full_eae55c154deb
import Theorems.hex_0e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Targets_Positivity_of_found_e11d3cd2c76f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
universe u v w
namespace GroundTheory.Heights₂.Heights.Targets
namespace Positivity
theorem _root_.solution {K : Type u} [Fintype K] (F : Type w) [Field F] (ι : K → Type v)
    [∀ k, Fintype (ι k)] : ReciprocityTheory.ChartRestriction.G.AI.I1.PositivityStatement F ι :=
  Positivity.of_found SegreDivisor.full F ι
end Positivity
end GroundTheory.Heights₂.Heights.Targets
