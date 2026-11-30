-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_SegreDivisor_full_eae55c154deb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:28:22.927763+00:00
-- url     : https://prove2.me/submissions/29f02a20-7d2b-494b-948d-a6b0b796db1a

import Mathlib
import Definitions.hex_92.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDimBound
import Definitions.hex_83.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartFiniteIrrel
import Definitions.hex_ea.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreComponent
import Definitions.hex_63.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreDivisor
import Definitions.hex_f6.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Positivity
import Definitions.hex_51.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreAssembly
import Theorems.hex_c8.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreComponent_full_e75aacada896
import Theorems.hex_23.hex_34.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartDimBound_proof_6a924675a0df
import Theorems.hex_e3.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartFiniteIrrel_proof_62d1e613e153
import Theorems.hex_b8.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreComponent_proof_0fd69ae5c041
import Theorems.hex_9a.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreDivisor_proof_3b2d0867bb82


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
namespace SegreDivisor
theorem _root_.solution : SegreDivisor.Statement.{u, v, w} :=
  SegreDivisor.proof SegreComponent.full
end SegreDivisor
end GroundTheory.Heights₂.Heights.Targets
