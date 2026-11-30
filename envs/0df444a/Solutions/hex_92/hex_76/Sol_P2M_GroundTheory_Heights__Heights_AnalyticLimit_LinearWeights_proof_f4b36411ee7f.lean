-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_proof_f4b36411ee7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:30.02483+00:00
-- url     : https://prove2.me/submissions/e9680dd1-c590-4464-a7db-d24c618f3be3

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
import Theorems.hex_20.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_weight_isLinearMap_e3ba43a0c661
import Theorems.hex_dd.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_chernForm_isLinearMap_beaaf12bd46b
import Theorems.hex_8d.hex_09.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_System_curr_isSmoothPotForm_b5e63a2e7427

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace LinearWeights
theorem _root_.solution (hK : KaehlerBound.Statement) : LinearWeights.Statement := by
  refine ⟨fun A F Λ _ _ φ₀ φc c t => ⟨F.weight_isLinearMap φ₀ φc c t,
    fun x y => F.chernForm_isLinearMap c t x y⟩, ?_⟩
  intro D X _ A R S hr
  obtain ⟨Om, h1, h2⟩ := hK A R
  exact ⟨Om, |R.C| + |S.C|, fun t ht hl he => S.curr_isSmoothPotForm hr Om h1 h2 t ht hl he⟩
end LinearWeights
end GroundTheory.Heights₂.Heights.AnalyticLimit
