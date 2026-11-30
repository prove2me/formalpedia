-- Prove2me | solution 1 for Formalism.L2.Th1.A.Q1.first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:59:04.291282+00:00
-- url     : https://prove2.me/submissions/8fd1f47f-2623-4be5-85f9-e56baccc360b

import Definitions.hex_3c.hex_a5.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementQ
import Definitions.hex_26.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowDouble
import Definitions.hex_f0.hex_fd.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_DifferenceLinearCoeff
import Theorems.hex_62.hex_d3.Thm_Formalism_L2_Th1_A_Q1_div_diag
import Theorems.hex_06.hex_5a.Thm_Formalism_L2_Th1_A_Q1_coeff_lin
import Theorems.hex_03.hex_6c.Thm_Formalism_L2_Th1_A_Q1_difference_diagonal
import Theorems.hex_8b.hex_9c.Thm_Formalism_L2_Th1_A_Q1_difference_linear_coeff
import Theorems.hex_21.hex_1c.Thm_Formalism_ELL_CubeTwoAlt_div_diag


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
open Formalism.L2.Th1.A.Q1
open CubeR
local notation "cc" => MvPowerSeries.constantCoeff
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
namespace Formalism.L2.Th1.A.Q1
theorem _root_.solution : ∃ n₁ : MvPowerSeries (Fin 2) R, cc n₁ = 1 ∧ diff2 W = (U₁ - U₂) * n₁ := by
  obtain ⟨Q, hQ⟩ := div_diag (diff2 W) (difference_diagonal W)
  have h : diff2 W = (U₁ - U₂) * -Q := by rw [hQ]; ring
  refine ⟨-Q, ?_, h⟩
  rw [← coeff_lin, ← h, difference_linear_coeff]
end Formalism.L2.Th1.A.Q1
