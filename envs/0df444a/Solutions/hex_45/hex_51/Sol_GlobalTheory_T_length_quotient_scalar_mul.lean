-- Prove2me | solution 1 for GlobalTheory.T.length_quotient_scalar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:26:18.392459+00:00
-- url     : https://prove2.me/submissions/68b371d9-ae5d-4de3-bee9-e04f8281ae23

import Mathlib
import Definitions.hex_e6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientScalarMul
import Mathlib
import Definitions.hex_a4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientScalarMulStatement
import Theorems.hex_da.hex_58.Thm_GlobalTheory_length_quot_smul_range_finite_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [Nontrivial O] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M] (a : O), Module.length O (M ⧸ LinearMap.range (a • (LinearMap.id : M →ₗ[O] M))) = (Module.finrank O M : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by
  first | exact @GlobalTheory.length_quot_smul_range_finite_free | exact GlobalTheory.length_quot_smul_range_finite_free | (intros; apply GlobalTheory.length_quot_smul_range_finite_free <;> assumption)
end _root_.GlobalTheory.T
