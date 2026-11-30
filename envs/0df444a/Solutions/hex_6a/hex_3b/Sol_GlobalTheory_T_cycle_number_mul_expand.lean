-- Prove2me | solution 1 for GlobalTheory.T.cycle_number_mul_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:42:22.933066+00:00
-- url     : https://prove2.me/submissions/0bde44a5-c0a6-4c7f-9122-6b854758a317

import Mathlib
import Definitions.hex_a7.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberMulExpand
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_fc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberMulExpandStatement
import Theorems.hex_6c.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Num_cycNum_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (σ : Type) (Z : Ideal (MRing ι O) → ℤ) (cls : σ → K → ℤ) (H G : MvPolynomial σ ℝ) (Q : List (K → ℤ)), cycNum Z cls (H * G) Q = ∑ μ ∈ G.support, G.coeff μ * cycNum Z cls H (classList cls μ ++ Q) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.cycNum_mul | exact GlobalTheory.CompanionTheory.Ar.Num.cycNum_mul | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.cycNum_mul <;> assumption)
end _root_.GlobalTheory.T
