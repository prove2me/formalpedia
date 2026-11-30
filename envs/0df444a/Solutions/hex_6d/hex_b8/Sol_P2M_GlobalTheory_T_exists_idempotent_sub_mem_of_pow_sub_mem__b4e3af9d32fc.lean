-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_idempotent_sub_mem_of_pow_sub_mem__b4e3af9d32fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:02:09.430272+00:00
-- url     : https://prove2.me/submissions/41925e41-ee13-4dd1-8457-14deb8c86f5a

import Mathlib
import Definitions.hex_25.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentSubMemOfPowSubMem
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_4d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentSubMemOfPowSubMemStatement
import Theorems.hex_90.hex_e1.Thm_GlobalTheory_exists_idempotent_sub_mem_of_pow_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] {R : Type} [Ring R] [Algebra ℤ_[l] R] [Module.Finite ℤ_[l] R] (b : R), ∃ E : R, E * E = E ∧ ∀ (M : Submodule ℤ_[l] R) (c : R), (∀ n : ℕ, b ^ (n + 1) - c ∈ M) → E - c ∈ M := by
  first | exact @GlobalTheory.exists_idempotent_sub_mem_of_pow_sub_mem | exact GlobalTheory.exists_idempotent_sub_mem_of_pow_sub_mem | (intros; apply GlobalTheory.exists_idempotent_sub_mem_of_pow_sub_mem <;> assumption)
end _root_.GlobalTheory.T
