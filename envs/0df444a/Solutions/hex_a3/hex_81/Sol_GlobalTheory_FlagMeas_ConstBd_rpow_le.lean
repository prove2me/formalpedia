-- Prove2me | solution 1 for GlobalTheory.FlagMeas.ConstBd.rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:56:54.529128+00:00
-- url     : https://prove2.me/submissions/30664059-c51d-411e-a529-de4850436cdf

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
import Definitions.hex_f8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NegLogProdLValEtaLeAndPosStatement
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DedekindZetaResidueLeSixteenLogRootDiscrPowStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogUnitarySphereVolumeProductRatioLeLargeRankStatement
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySphereVolumeProductRatioAndInvBoundsStatement
import Definitions.hex_d8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeDedekindZetaRealValueAndLeZetaPowStatement
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagExplicitConstantLeExpNegHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas
open GlobalTheory.FlagMeas.ConstBd
namespace GlobalTheory.FlagMeas.ConstBd
theorem _root_.solution (v x : ℝ) (hv : 3 / 4 ≤ v) (hx : 0 ≤ x) : v ^ (-x) ≤ Real.exp (x / 3) := by
  have hv0 : 0 < v := by linarith
  rw [Real.rpow_def_of_pos hv0]
  apply Real.exp_le_exp.2
  have h1 := Real.one_sub_inv_le_log_of_pos hv0
  have h2 : v⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ hv0 (by norm_num)]; linarith
  nlinarith
end GlobalTheory.FlagMeas.ConstBd
