-- Prove2me | solution 2 for GlobalTheory.T.theta_submodule_chain_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:21.244843+00:00
-- url     : https://prove2.me/submissions/0edf6e26-6e6b-4bf4-a22e-4d9ba851cd67

import Mathlib
import Definitions.hex_90.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBounded
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_ThetaGLRank_boundedChains_thetaGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (χ : GL (Fin n) k →* ℂˣ), IsOpen {g | χ g = 1} →
    ∃ L : ℕ, ∀ (r : ℕ) (N : Fin r → Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)),
      StrictMono N → (∀ i, GlobalTheory.ThetaGLSub.IsSub χ (N i)) → r ≤ L := by
  first | exact @GlobalTheory.ThetaGLRank.boundedChains_thetaGL | exact GlobalTheory.ThetaGLRank.boundedChains_thetaGL | (intros; apply GlobalTheory.ThetaGLRank.boundedChains_thetaGL <;> assumption)
end _root_.GlobalTheory.T
