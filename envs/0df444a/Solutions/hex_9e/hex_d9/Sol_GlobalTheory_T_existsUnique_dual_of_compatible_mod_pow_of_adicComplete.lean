-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_dual_of_compatible_mod_pow_of_adicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:43.205681+00:00
-- url     : https://prove2.me/submissions/89621a21-de88-4992-9b8d-005b49a0a529

import Mathlib
import Definitions.hex_b4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualOfCompatibleModPow
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_81.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualOfCompatibleModPowStatement
import Theorems.hex_99.hex_60.Thm_GlobalTheory_PDiv_exists_unique_dual_of_compatible_mod_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (a : O) [IsAdicComplete (Ideal.span {a}) O] (u : ∀ n : ℕ, M →ₗ[O] O ⧸ Ideal.span {a ^ n}), (∀ n w (x : O), u (n + 1) w = Ideal.Quotient.mk _ x → u n w = Ideal.Quotient.mk _ x) → ∃! l : Module.Dual O M, ∀ n w, Ideal.Quotient.mk _ (l w) = u n w := by
  first | exact @GlobalTheory.PDiv.exists_unique_dual_of_compatible_mod_pow | exact GlobalTheory.PDiv.exists_unique_dual_of_compatible_mod_pow | (intros; apply GlobalTheory.PDiv.exists_unique_dual_of_compatible_mod_pow <;> assumption)
end _root_.GlobalTheory.T
