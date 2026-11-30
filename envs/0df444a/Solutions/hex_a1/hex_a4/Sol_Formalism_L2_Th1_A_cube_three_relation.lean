-- Prove2me | solution 1 for Formalism.L2.Th1.A.cube_three_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T01:22:34.643489+00:00
-- url     : https://prove2.me/submissions/e6e2897f-5d69-43b7-a1b0-7993234b5843

import Definitions.hex_f7.hex_45.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementI
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_9e.hex_52.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupConstCoeffZero
import Theorems.hex_fc.hex_61.Thm_Formalism_L2_Th1_A_CubeR_map_cubic_lhs
import Theorems.hex_2d.hex_b5.Thm_Formalism_L2_Th1_A_CubeR_map_cubic_sum
import Theorems.hex_93.hex_67.Thm_Formalism_L2_Th1_A_CubeR_three_univ
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_a4.hex_ca.Thm_Formalism_L2_Th1_A_Univ_map_eq
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open CubeR Univ
namespace Formalism.L2.Th1.A
theorem _root_.solution : CubeThreeR.{u} := by
  intro R _ W t row
  obtain ⟨e, he, h⟩ := three_univ
  refine ⟨MvPowerSeries.map (φ_of W) e, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_map, he, map_neg, map_one]
  · have := congrArg (MvPowerSeries.map (φ_of W)) h
    simp only [map_mul, map_sub, map_cubic_lhs, map_cubic_sum, MvPowerSeries.map_X, map_eq] at this
    exact this
end Formalism.L2.Th1.A
