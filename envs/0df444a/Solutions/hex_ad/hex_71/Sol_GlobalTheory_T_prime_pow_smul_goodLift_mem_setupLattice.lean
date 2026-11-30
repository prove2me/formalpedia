-- Prove2me | solution 1 for GlobalTheory.T.prime_pow_smul_goodLift_mem_setupLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:29.186425+00:00
-- url     : https://prove2.me/submissions/1d1127d9-a881-432c-ac1c-02dac5b6e699

import Mathlib
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimePowSmulGoodLiftMemSetupLattice
import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ca.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimePowSmulGoodLiftMemSetupLatticeStatement
import Theorems.hex_ab.hex_4d.Thm_GlobalTheory_goodLift_pow_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (S : JMB.Setup g) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N₀ n : ℕ), S.Ok → ∀ y ∈ AddSubgroup.closure {y : Fin g → ℂ | ∃ κ ∈ JMB.OK S.d, ‖JMB.lamA lam ((starRingEnd ℂ) κ)‖ ≤ (p : ℝ) ^ (-(2 * n : ℤ)) ∧ ∃ x ∈ S.La, y = (κ * (N₀ : ℂ) / (p : ℂ) ^ n) • x}, ((p : ℂ) ^ n) • y ∈ S.La := by
  first | exact @GlobalTheory.goodLift_pow_smul_mem | exact GlobalTheory.goodLift_pow_smul_mem | (intros; apply GlobalTheory.goodLift_pow_smul_mem <;> assumption)
end _root_.GlobalTheory.T
