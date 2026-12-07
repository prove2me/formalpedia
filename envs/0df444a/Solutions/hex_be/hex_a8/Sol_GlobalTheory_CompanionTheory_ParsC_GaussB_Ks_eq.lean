-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:29:59.760487+00:00
-- url     : https://prove2.me/submissions/de466e6f-f477-4e34-8472-d054ec131387

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_2a.hex_27.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_eq
import Theorems.hex_89.hex_ee.Thm_GroundTheory_LocalField_Abstract_norm_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (v w : ℂ) :
    Kf (ε • (w - v)) = (1 + (ε * ‖w - v‖) ^ 2) * gw ε v w := by
  have hn : ‖ε • (w - v)‖ = ε * ‖w - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
  unfold Kf
  rw [hn, gw_eq]
  congr 2
  ring
end GlobalTheory.CompanionTheory.ParsC.GaussB
