-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_pid_subalgebra_padicInt_contains_fractions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:24:24.677778+00:00
-- url     : https://prove2.me/submissions/f6e2ea1b-bfb6-402a-a400-fe09bc39ddbb

import Mathlib
import Definitions.hex_81.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePidSubalgebraDivPadicInt
import Mathlib
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePidSubalgebraDivPadicIntStatement
import Theorems.hex_85.hex_3d.Thm_GlobalTheory_exists_finite_pid_subalgebra_div_padicInt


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℤ_[p] Ω], Function.Injective (algebraMap ℤ_[p] Ω) →
  ∀ S : Finset Ω, (∀ s ∈ S, IsAlgebraic ℤ_[p] s) →
  ∃ R : Subalgebra ℤ_[p] Ω, Module.Finite ℤ_[p] R ∧ IsPrincipalIdealRing R ∧ ∀ s ∈ S, ∃ a ∈ R, ∃ b ∈ R, s = a / b := by
  first | exact @GlobalTheory.exists_finite_pid_subalgebra_div_padicInt | exact GlobalTheory.exists_finite_pid_subalgebra_div_padicInt | (intros; apply GlobalTheory.exists_finite_pid_subalgebra_div_padicInt <;> assumption)
end _root_.GlobalTheory.T
