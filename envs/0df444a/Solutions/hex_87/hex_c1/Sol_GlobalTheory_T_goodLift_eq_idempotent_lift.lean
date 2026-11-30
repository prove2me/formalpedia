-- Prove2me | solution 1 for GlobalTheory.T.goodLift_eq_idempotent_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:18.49107+00:00
-- url     : https://prove2.me/submissions/87bb1ca3-5307-4e01-bba5-fd67a28e26d1

import Mathlib
import Definitions.hex_1e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLift
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_a2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLiftStatement
import Theorems.hex_09.hex_97.Thm_GlobalTheory_MomN_goodLift_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (lam : Qbar →+* ℂ_[q]) (g : ℕ) (S : Setup g) (r : ℕ) (b : Fin r → Fin g → ℂ) (e : (Fin g → ℂ) → ℂ) (t : Fin g → ℂ), S.Ok → GlobalTheory.MomOne.Split S.d q → S.NNBasis q b → S.IsTheta e → ∀ N₀ : ℕ, 0 < N₀ → Nat.Coprime N₀ q → (N₀ : ℂ) • t ∈ S.La → ∀ (n : ℕ), ∀ y ∈ AddSubgroup.closure {y : Fin g → ℂ | ∃ κ ∈ OK S.d, ‖lamA lam (conj κ)‖ ≤ (q : ℝ) ^ (-(2 * n : ℤ)) ∧ ∃ x ∈ S.La, y = (κ * (N₀ : ℂ) / (q : ℂ) ^ n) • x}, (∃ z : ℤ, (beta S.d S.Hm y y).re = z) ∧ ∃ (m : ℕ) (eps : ℂ) (yt : Fin r → Fin (q ^ n)), IsIdem lam S.d m eps ∧ 2 * n ≤ m ∧ (∀ i, ∃ z : ℤ, (hf S.Hm (eps • b i) t).im = z) ∧ opW S.d S.Hm y (opU S.Hm t e) = opW S.d S.Hm (liftY q n eps b yt) (opU S.Hm t e) ∧ ∀ a : Fin r → ℕ, kap S.Hm (∑ i, (a i : ℂ) • b i) y = kap S.Hm (vecA n b fun i => (a i : ℤ_[q])) (liftY q n eps b yt) := by
  first | exact @GlobalTheory.MomN.goodLift_eq | exact GlobalTheory.MomN.goodLift_eq | (intros; apply GlobalTheory.MomN.goodLift_eq <;> assumption)
end _root_.GlobalTheory.T
