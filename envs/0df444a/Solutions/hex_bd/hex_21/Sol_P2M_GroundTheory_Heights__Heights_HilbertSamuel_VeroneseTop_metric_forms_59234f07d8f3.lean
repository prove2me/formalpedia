-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_forms_59234f07d8f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:57:02.401742+00:00
-- url     : https://prove2.me/submissions/210224e6-9200-4d1b-a142-fc8088a30103

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_53.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIMultilin
import Definitions.hex_3f.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseTop
import Theorems.hex_33.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_sum_wt_mul_655f4eacbc48
import Theorems.hex_03.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_fs_sq_084295090674
import Theorems.hex_01.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_fs_nonneg_1c4d6cb0251e
import Theorems.hex_b9.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_nonneg_e4958ac90fb5
import Theorems.hex_f7.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_sq_e9ef378a4707
import Theorems.hex_96.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_formApply_forms_ff939b5c659f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseTop
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseTop
theorem _root_.solution (D : ℕ) (w : Ix (Fin (D + 1)) → ℂ) :
    (Veronese.metric D).ρ (formApply (Veronese.forms D) w) =
      (fsMetric (Ix (Fin (D + 1)))).ρ w * (fsMetric (Ix (Fin (D + 1)))).ρ w := by
  have h0 : 0 ≤ (Veronese.metric D).ρ (formApply (Veronese.forms D) w) :=
    metric_nonneg D _
  have h1 : 0 ≤ (fsMetric (Ix (Fin (D + 1)))).ρ w * (fsMetric (Ix (Fin (D + 1)))).ρ w :=
    mul_nonneg (fs_nonneg w) (fs_nonneg w)
  refine (sq_eq_sq₀ h0 h1).1 ?_
  have hw : (fsMetric (Ix (Fin (D + 1)))).ρ w * (fsMetric (Ix (Fin (D + 1)))).ρ w =
      ∑ i : Fin (D + 1), ‖w ⟨(), i⟩‖ ^ 2 := by
    rw [← sq, fs_sq, Fintype.sum_sigma, Fintype.sum_unique]
  rw [hw, metric_sq, ← sum_wt_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [formApply_forms, norm_mul, mul_pow]
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseTop
