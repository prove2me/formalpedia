-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory.BuiltO.transfer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T12:26:46.008987+00:00
-- url     : https://prove2.me/submissions/6f59de56-0fcd-4881-aca4-40fceed41018

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_f3.hex_bc.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedScore
import Definitions.hex_ef.hex_f3.Def_Submission_ThreeSum_TernaryPhysicalDigitSpan
import Definitions.hex_75.hex_88.Def_Submission_ThreeSum_TernaryWantedBatchCount
import Definitions.hex_14.hex_71.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryTensorFactoryScaled
import Definitions.hex_0c.hex_2e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryNativeTensorScore
import Definitions.hex_cc.hex_43.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernarySeedScoreFactory

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory
open Light
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {lim : Limits}
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory
namespace BuiltO
theorem _root_.solution {C : Config} {D : Data C} {μ ν ξ : ℕ → ℤ} {cutoff depth : ℕ}
    (G : AppendGuard C D lim depth μ) (H : BuiltO C D μ ν) (K : Kept ν ξ cutoff)
    (hcut : C.Onew+C.nO≤cutoff) : BuiltO C D μ ξ := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro x hx; rw [K x (by have := G.BC; have := G.CO; omega),H.1.1.1 x hx]
  · intro i hi; rw [K _ (by have := G.BC; have := G.CO; omega),H.1.1.2 i hi]
  · intro i hi; rw [K _ (by have := G.CO; omega),H.1.2 i hi]
  · intro i hi; rw [K _ (by omega),H.2 i hi]
end BuiltO
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalSeedScoreFactory
