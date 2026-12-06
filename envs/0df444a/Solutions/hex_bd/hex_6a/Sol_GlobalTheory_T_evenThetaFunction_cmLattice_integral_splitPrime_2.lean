-- Prove2me | solution 2 for GlobalTheory.T.evenThetaFunction_cmLattice_integral_splitPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:20.860596+00:00
-- url     : https://prove2.me/submissions/9bbd4355-325e-44be-92de-18a6d14ab0e6

import Mathlib
import Definitions.hex_38.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaFunctionCmLatticeIntegralSplitPrime
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaFunctionCmLatticeIntegralSplitPrimeStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_3b.hex_a4.Thm_GlobalTheory_MomN_latInt_th0_of_split_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → jacobiSym (-(D.host.d : ℤ)) q = 1 → Nat.Coprime (Ideal.absNorm cc) q → ∀ (ι : ℂ ≃+* ℂ_[q]) (δ₀ : ℂ) (θ : ℂ → ℂ) (Ω : ℂ_[q]), Per D.host.d ι δ₀ θ Ω → LatInt ι (Ω / ι δ₀) (lamOf D cc δ) B.th0 := by
  first | exact @GlobalTheory.MomN.latInt_th0_of_split_prime | exact GlobalTheory.MomN.latInt_th0_of_split_prime | (intros; apply GlobalTheory.MomN.latInt_th0_of_split_prime <;> assumption)
end _root_.GlobalTheory.T
