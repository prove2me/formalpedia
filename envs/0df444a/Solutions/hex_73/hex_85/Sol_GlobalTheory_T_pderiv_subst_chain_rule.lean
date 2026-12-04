-- Prove2me | solution 1 for GlobalTheory.T.pderiv_subst_chain_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:37.589649+00:00
-- url     : https://prove2.me/submissions/8090de0d-f218-4c7a-973e-67385a2c9eea

import Mathlib
import Definitions.hex_d8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivSubstChainRule
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivSubstChainRuleStatement
import Theorems.hex_00.hex_10.Thm_GlobalTheory_PSChain_pderiv_subst_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ] (a : σ → MvPowerSeries τ R), (∀ s, constantCoeff (a s) = 0) → ∀ (f : MvPowerSeries σ R) (k : τ), pderiv R k (subst a f) = ∑ j, subst a (pderiv R j f) * pderiv R k (a j) := by
  first | exact @GlobalTheory.PSChain.pderiv_subst_chain | exact GlobalTheory.PSChain.pderiv_subst_chain | (intros; apply GlobalTheory.PSChain.pderiv_subst_chain <;> assumption)
end _root_.GlobalTheory.T
