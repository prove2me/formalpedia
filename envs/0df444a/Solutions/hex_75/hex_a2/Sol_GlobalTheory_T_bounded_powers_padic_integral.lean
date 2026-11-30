-- Prove2me | solution 1 for GlobalTheory.T.bounded_powers_padic_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:21:16.715403+00:00
-- url     : https://prove2.me/submissions/a28c3dc9-97eb-4e00-8893-d74cb1e89b6b

import Mathlib
import Definitions.hex_0c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilOrbitalMeasure
import Mathlib
import Definitions.hex_a2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPowersPadicIntegral
import Theorems.hex_10.hex_ef.Thm_GlobalTheory_norm_conj_le_one_of_bounded_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [CommRing M] [Algebra ℚ M] (q : ℕ) [Fact q.Prime] (ι : Type) [Fintype ι] (f : M →ₗ[ℚ] (ι → ℚ)), Function.Injective f → ∀ (a : M) (B : ℝ), (∀ (k : ℕ) (i : ι), ‖((f (a ^ k) i : ℚ) : ℚ_[q])‖ ≤ B) → ∀ τ : M →+* PadicAlgCl q, ‖τ a‖ ≤ 1 := by
  first | (exact @GlobalTheory.norm_conj_le_one_of_bounded_coords) | (exact GlobalTheory.norm_conj_le_one_of_bounded_coords) | (intros; apply GlobalTheory.norm_conj_le_one_of_bounded_coords <;> assumption)
end _root_.GlobalTheory.T
