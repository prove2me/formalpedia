-- Prove2me | solution 1 for GlobalTheory.T.class_group_torsion_principal_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:30:17.652915+00:00
-- url     : https://prove2.me/submissions/0ddc76c1-229b-471c-9456-0a84c4557a84

import Mathlib
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPower
import Mathlib
import Definitions.hex_75.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPowerStatement
import Theorems.hex_da.hex_12.Thm_GlobalTheory_exists_pow_eq_span_singleton_of_intCast_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] [IsFractionRing A K] (M : ℤ), M ≠ 0 →
    (∀ I J : Submodule A K, I * J = 1 →
      ∃ x : K, x ≠ 0 ∧ Submodule.span A {x} * I ≤ 1 ∧ (M : K) ∈ Submodule.span A {x} * I) →
    ∀ I J : Submodule A K, I * J = 1 → ∃ e : ℕ, 0 < e ∧ ∃ x : K, I ^ e = Submodule.span A {x} := by
  first | exact @GlobalTheory.exists_pow_eq_span_singleton_of_intCast_mem | exact GlobalTheory.exists_pow_eq_span_singleton_of_intCast_mem | (intros; apply GlobalTheory.exists_pow_eq_span_singleton_of_intCast_mem <;> assumption)
end _root_.GlobalTheory.T
