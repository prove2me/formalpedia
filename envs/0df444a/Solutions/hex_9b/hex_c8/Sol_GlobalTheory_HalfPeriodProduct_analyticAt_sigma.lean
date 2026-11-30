-- Prove2me | solution 1 for GlobalTheory.HalfPeriodProduct.analyticAt_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:07.952179+00:00
-- url     : https://prove2.me/submissions/5dd35bd1-7de2-44f6-bb22-5d1a2e6aebba

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
import Theorems.hex_4a.hex_d4.Thm_Formalism_L2_Th1_F_sigmaEntire


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.HalfPeriodProduct
theorem _root_.solution (L : PeriodPair) (b z₀ : ℂ) : AnalyticAt ℂ (fun z => wSigma L (z + b)) z₀ :=
  ((sigmaEntire L).comp (differentiable_id.add_const b)).analyticAt z₀
end GlobalTheory.HalfPeriodProduct
