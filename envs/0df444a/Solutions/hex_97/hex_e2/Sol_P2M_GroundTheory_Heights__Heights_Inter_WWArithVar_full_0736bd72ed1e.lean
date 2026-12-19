-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_WWArithVar_full_0736bd72ed1e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:49:50.76979+00:00
-- url     : https://prove2.me/submissions/22591364-ee09-4ccb-9617-dc39991b82f4

import Mathlib
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Theorems.hex_8d.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_YYRatioBasis_full_1e7f7dc53366
import Theorems.hex_79.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseRatioBasis_full_2916d17c7e1f
import Theorems.hex_d3.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartDetRatio_full_b4341a954cf1
import Theorems.hex_91.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartDualRational_full_c82ea3d84c1d
import Theorems.hex_95.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Inter_WWRatioBasis_full_dda4d82e2b30
import Theorems.hex_59.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRatioBasis_full_f450dbb40b2c
import Theorems.hex_8c.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_WWArithVar_proof_15d96a447946


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Inter
namespace WWArithVar
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.WWArithVar.Statement :=
  GroundTheory.Heights₂.Heights.Inter.WWArithVar.proof GroundTheory.Heights₂.Heights.Inter.BaseRatioBasis.full GroundTheory.Heights₂.Heights.Inter.ChartDetRatio.full GroundTheory.Heights₂.Heights.Inter.ChartDualRational.full GroundTheory.Heights₂.Heights.Inter.YYRatioBasis.full GroundTheory.Heights₂.Heights.Inter.WWRatioBasis.full GroundTheory.Heights₂.Heights.Inter.DiagRatioBasis.full
end WWArithVar
end GroundTheory.Heights₂.Heights.Inter
