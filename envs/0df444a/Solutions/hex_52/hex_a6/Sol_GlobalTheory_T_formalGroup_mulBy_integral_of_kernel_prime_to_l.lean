-- Prove2me | solution 1 for GlobalTheory.T.formalGroup_mulBy_integral_of_kernel_prime_to_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:19.421186+00:00
-- url     : https://prove2.me/submissions/91778dac-d31f-432e-a5d8-1df2803b6c7f

import Mathlib
import Definitions.hex_a2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupMulByIntegralOfKernelPrimeToL
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_72.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupMulByIntegralOfKernelPrimeToLStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_Honda_mulBy_coefLe_of_kernel_prime_to


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : PeriodPair) (l : ℕ) [Fact l.Prime], 5 ≤ l → ∀ (ι : ℂ ≃+* ℂ_[l]), ‖ι L.g₂‖ ≤ 1 → ‖ι L.g₃‖ ≤ 1 → ‖ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2‖ = 1 → ∀ (β : ℂ) (N : ℕ), Formalism.L2.Th1.F.MulStable L β → ‖ι β‖ = 1 → 0 < N → ¬ l ∣ N → (∀ z, β * z ∈ L.lattice → (N : ℂ) * z ∈ L.lattice) → CoefLe 1 (Formalism.L2.Th1.C.mulBy (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃))) (Formalism.L2.Th1.A.expSer (Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃))) (ι β)) := by
  first | exact @GlobalTheory.Honda.mulBy_coefLe_of_kernel_prime_to | exact GlobalTheory.Honda.mulBy_coefLe_of_kernel_prime_to | (intros; apply GlobalTheory.Honda.mulBy_coefLe_of_kernel_prime_to <;> assumption)
end _root_.GlobalTheory.T
