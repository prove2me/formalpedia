-- Prove2me | solution 1 for GlobalTheory.T.detPowerProduct_mul_mem_delW_shift_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:21:39.25752+00:00
-- url     : https://prove2.me/submissions/1ea0da03-b052-4651-9440-4419baa2d985

import Mathlib
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_4c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIffStatement
import Theorems.hex_e6.hex_dd.Thm_GlobalTheory_DetShiftWeyl_detPow_mul_mem_delW_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IntegralityCompare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (T : Type) [Fintype T] (N : ℕ) (ν : T → Fin N → ℕ) (k : T → ℕ)
    (Φ : MvPolynomial (T × Fin N × Fin N) ℂ_[p]),
    ((fun y => (∏ τ, (y τ).det ^ k τ) * polFun Φ y) ∈ WeylLatticeDuality.DelW p T N (fun τ r => ν τ r + k τ) ↔
      polFun Φ ∈ WeylLatticeDuality.DelW p T N ν) := by
  first | exact @GlobalTheory.DetShiftWeyl.detPow_mul_mem_delW_iff | exact GlobalTheory.DetShiftWeyl.detPow_mul_mem_delW_iff | (intros; apply GlobalTheory.DetShiftWeyl.detPow_mul_mem_delW_iff <;> assumption)
end _root_.GlobalTheory.T
