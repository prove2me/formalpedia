-- Prove2me | solution 1 for Formalism.L2.Th1.GD.JetsLin_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:49:04.188301+00:00
-- url     : https://prove2.me/submissions/6484934d-08c2-45e8-bb42-7971be6ba780

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Theorems.hex_a6.hex_18.Thm_Formalism_L2_Th1_GD_JL_linSub_linSub
import Theorems.hex_c5.hex_bc.Thm_Formalism_L2_Th1_GD_JL_linSub_tens4
import Theorems.hex_88.hex_86.Thm_Formalism_L2_Th1_GD_JL_fourth_root_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_38.hex_20.Thm_Formalism_L2_Th1_G_InflationOneCocycles_jetsIn_half_sqSum
import Theorems.hex_6d.hex_5e.Thm_Formalism_L2_Th1_G_InflationOneCocycles_shapeAt_one
import Theorems.hex_71.hex_5a.Thm_Formalism_L2_Th1_G_cc_sqSum
import Theorems.hex_ac.hex_54.Thm_Formalism_L2_Th1_G_jetsIn_linSub
import Theorems.hex_56.hex_d0.Thm_Formalism_L2_Th1_G_jetsIn_mul
import Theorems.hex_96.hex_75.Thm_Formalism_L2_Th1_G_jetsIn_mvExp
import Theorems.hex_2f.hex_44.Thm_Formalism_L2_Th1_G_jetsIn_neg
import Theorems.hex_2a.hex_fb.Thm_Formalism_L2_Th1_G_jets_fourth_holds
import Theorems.hex_9d.hex_b1.Thm_Formalism_L2_Th1_G_shape_orthogonal_holds
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open JL
namespace Formalism.L2.Th1.GD
theorem _root_.solution : JetsLin := by
  intro K _ _ _ l linv ph hlp hu hph hj h2 n _ T γ G hG hT ν _ M Cm hC hM
  obtain ⟨J, hJ, hJe⟩ := shape_orthogonal_holds K l linv ph 1 hlp hu hph (InflationOneCocycles.shapeAt_one hlp hph hj)
    (Fin 4 × n) (fun _ => (1 : K)) (fun _ => by rw [norm_one]) G hG
  have hq : JetsIn (unitBall K)
      (MvPowerSeries.C (jet l ph 2 / 2) * sqSum (fun _ : Fin 4 × n => (1 : K))) :=
    InflationOneCocycles.jetsIn_half_sqSum (hj 2 (by norm_num)) fun _ => (unitBall K).one_mem
  have c0 : MvPowerSeries.constantCoeff
      (-(MvPowerSeries.C (jet l ph 2 / 2) * sqSum (fun _ : Fin 4 × n => (1 : K)))) = 0 := by
    rw [map_neg, map_mul, cc_sqSum, mul_zero, neg_zero]
  have k1 : JetsIn (unitBall K) (linSub γ (tens4 T)) := by
    rw [hT, hJe]
    exact jetsIn_mul (jetsIn_mvExp c0 (jetsIn_neg hq)) hJ
  have k2 : JetsIn (unitBall K) (linSub Cm (linSub γ (tens4 T))) := jetsIn_linSub hC k1
  have e : (fun (w : Fin 4 × n) (x : Fin 4 × ν) => ∑ w', γ w w' * Cm w' x) = four M := by
    funext w x
    exact hM w.1 w.2 x.1 x.2
  rw [linSub_linSub, e, linSub_tens4] at k2
  exact jets_fourth_holds K (unitBall K) ν (linSub M T) fourth_root_mem k2
end Formalism.L2.Th1.GD
