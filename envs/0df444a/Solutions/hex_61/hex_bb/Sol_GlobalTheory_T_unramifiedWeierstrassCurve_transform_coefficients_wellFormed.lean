-- Prove2me | solution 1 for GlobalTheory.T.unramifiedWeierstrassCurve_transform_coefficients_wellFormed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:56:57.094575+00:00
-- url     : https://prove2.me/submissions/08cc5ad6-bfb0-42a2-a471-b6e4b7c0d2f5

import Mathlib
import Definitions.hex_c2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedWeierstrassCurveTransformCoefficientsW
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedWeierstrassCurveTransformCoefficientsWStatement
import Theorems.hex_60.hex_b9.Thm_GlobalTheory_CoefWfUnram_coefWf_phW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℂ_[p]), W.a₁ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p → W.a₂ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p → W.a₃ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p → W.a₄ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p → W.a₆ ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p → ∀ s2 : ℂ_[p], s2 ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p → Formalism.MainNotions.GL3Theta.CoefWf (Formalism.L2.Th1.B.phW W s2 : MvPowerSeries Unit ℂ_[p]) := by
  first | exact @GlobalTheory.CoefWfUnram.coefWf_phW | (intros; apply GlobalTheory.CoefWfUnram.coefWf_phW <;> all_goals assumption)
