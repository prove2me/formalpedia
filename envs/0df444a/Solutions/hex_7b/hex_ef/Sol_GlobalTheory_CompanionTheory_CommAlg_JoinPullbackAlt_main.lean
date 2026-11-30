-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CommAlg.JoinPullbackAlt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:02:41.951368+00:00
-- url     : https://prove2.me/submissions/7e29f3ba-5f66-40cc-8dd6-a2a410be28d0

import Mathlib
import Definitions.hex_ce.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerRest
import Definitions.hex_20.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtension
import Definitions.hex_9b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionUnique
import Definitions.hex_4c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ImportsAlt
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Num_BundleOfFamily_main
import Theorems.hex_e7.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullExists_main
import Theorems.hex_17.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullPreserve_pull_preserve
import Theorems.hex_79.hex_78.Thm_UpperTheory_Reformulated_B_Ydb6_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg GlobalTheory.CompanionTheory.CommAlg.JoinPullbackAlt
namespace GlobalTheory.CompanionTheory.CommAlg.JoinPullbackAlt
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.JoinPullbackAlt.Statement := by
  classical
  intro O _ _ _ Ω _ _ K _ ι _ x K' _ ι' _ z N V _ _ E E' hE
  obtain ⟨EB, hEB⟩ := (GlobalTheory.CompanionTheory.Ar.Num.PullExists.main O Ω K ι x N V E).1 K' ι' z
  obtain ⟨E'B, hE'B⟩ := (GlobalTheory.CompanionTheory.Ar.Num.PullExists.main O Ω K ι x N V E').1 K' ι' z
  exact ⟨EB, E'B, hEB, hE'B,
    (GlobalTheory.CompanionTheory.Ar.Num.PullPreserve.pull_preserve O Ω K ι x N V E E' K' ι' z EB E'B hEB hE'B).2.1 hE⟩
end GlobalTheory.CompanionTheory.CommAlg.JoinPullbackAlt
