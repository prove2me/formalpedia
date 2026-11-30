-- Prove2me | solution 1 for Formalism.L2.Th1.A.x_derivative_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T17:13:43.959994+00:00
-- url     : https://prove2.me/submissions/90515158-f6c0-463a-85d8-bbcbe83c51c8

import Definitions.hex_13.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementC
import Definitions.hex_94.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementT
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_c9.hex_55.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveL
import Theorems.hex_30.hex_95.Thm_Formalism_L2_Th1_A_CurveL_isDer_DL
import Theorems.hex_da.hex_53.Thm_Formalism_L2_Th1_A_CurveL_DL_C
import Theorems.hex_8e.hex_4c.Thm_Formalism_L2_Th1_A_CurveL_constCurve_DL
import Theorems.hex_50.hex_5c.Thm_Formalism_L2_Th1_A_CurveL_isFlow_xL_yL
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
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
universe u
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open CurveL
namespace Formalism.L2.Th1.A
theorem _root_.solution : XLSq.{u} := by
  unfold XLSq
  intro R _ W
  obtain ⟨heq, hx, hy⟩ := isFlow_xL_yL W
  obtain ⟨c1, c2, c3, c4, c6⟩ := constCurve_DL W
  have hD := isDer_DL W
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have h1 : DL W 1 = 0 := by simpa using DL_C W 1
  have h2 : DL W 2 = 0 := by
    rw [show (2 : LaurentSeries R) = 1 + 1 by norm_num, hD.1, h1, add_zero]
  have hb2 : HahnSeries.C W.b₂ = (curveL W).b₂ := by simp
  have hb4 : HahnSeries.C W.b₄ = (curveL W).b₄ := by simp
  have hb6 : HahnSeries.C W.b₆ = (curveL W).b₆ := by simp
  rw [hb2, hb4, hb6]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  constructor
  · rw [hx]
    linear_combination 4 * heq
  · rw [hx, hD.1, hD.1, hD.2, hD.2, h2, c1, c3, hy, hx]
    ring
end Formalism.L2.Th1.A
