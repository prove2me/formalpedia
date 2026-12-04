-- Prove2me | solution 1 for GlobalTheory.T.iteratedDeriv_th0_zero_mem_Qbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:20:05.825645+00:00
-- url     : https://prove2.me/submissions/f69ed480-4aef-49d1-8118-efdc2292dfe3

import Mathlib
import Definitions.hex_cb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraic
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraicStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_06.hex_d8.Thm_GlobalTheory_ThetaZeroAlg_evenTheta_iteratedDeriv_zero_algebraic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ k : ℕ, iteratedDeriv k B.th0 0 ∈ Qbar := by
  first | exact @GlobalTheory.ThetaZeroAlg.evenTheta_iteratedDeriv_zero_algebraic | exact GlobalTheory.ThetaZeroAlg.evenTheta_iteratedDeriv_zero_algebraic | (intros; apply GlobalTheory.ThetaZeroAlg.evenTheta_iteratedDeriv_zero_algebraic <;> assumption)
end _root_.GlobalTheory.T
