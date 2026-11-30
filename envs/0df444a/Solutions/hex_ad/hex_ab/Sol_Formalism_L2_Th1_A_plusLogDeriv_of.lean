-- Prove2me | solution 1 for Formalism.L2.Th1.A.plusLogDeriv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T17:18:41.026838+00:00
-- url     : https://prove2.me/submissions/43b04e3e-3c07-4530-a021-d4d564969b46

import Definitions.hex_e3.hex_1c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementP
import Definitions.hex_94.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementT
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
import Definitions.hex_00.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowTrans
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_9b.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_ToLTDenMulInv
import Theorems.hex_4f.hex_c2.Thm_Formalism_L2_Th1_A_Plus_toL_tS_mul
import Theorems.hex_cf.hex_c2.Thm_Formalism_L2_Th1_A_Plus_equation_C
import Theorems.hex_44.hex_ed.Thm_Formalism_L2_Th1_A_Plus_chord
import Theorems.hex_0c.hex_e6.Thm_Formalism_ELL_FormalGroupPointsTorsion_chord
import Theorems.hex_79.hex_85.Thm_Formalism_ELL_WeierstrassChordSeries_chord
import Theorems.hex_4e.hex_7d.Thm_Formalism_L2_Th1_A_flowLogDerivative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Plus
namespace Formalism.L2.Th1.A
theorem _root_.solution (hDL : DLSpec.{u}) (hFL : FlowL.{u}) : PlusLogDeriv.{u} := by
  intro R _ W xP yP hP
  obtain ⟨hDer, hConst, hC, -⟩ := hDL R W
  have hx := (chord W hFL hP).1
  have hx' := (chord W hFL ((WeierstrassCurve.Affine.equation_neg xP yP).2 hP)).1
  have h := flowLogDerivative _ (curveL W) (DL W) (xL W) (yL W) (HahnSeries.C xP)
    (HahnSeries.C yP) (toL (tS W xP)) hDer hConst (hFL R W).1 (equation_C W hP) (hC xP) (hC yP)
    (toL_tS_mul W xP)
  rw [WeierstrassCurve.Affine.map_negY] at h
  rw [slopeL] at hx hx'
  rw [hx, hx', h]
end Formalism.L2.Th1.A
