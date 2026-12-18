-- Prove2me | solution 1 for GlobalTheory.T.length_ge_finrank_of_semilinear_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:39:28.609836+00:00
-- url     : https://prove2.me/submissions/964ca165-d75d-43c6-a88c-7a195de349e5

import Mathlib
import Definitions.hex_72.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthGeFinrankOfSemilinearSurjective
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthGeFinrankOfSemilinearSurjectiveStatement
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_Dieu_length_ge_finrank_of_semilinear_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (N U : Type) [AddCommGroup N] [Module (WittVector p k) N] [AddCommGroup U] [Module k U] [Module.Finite k U] (e : (WittVector p k) ≃+* (WittVector p k)) (θ : N →+ U), Function.Surjective θ → (∀ (a : (WittVector p k)) n, θ (e a • n) = WittVector.constantCoeff a • θ n) → ∀ L : Submodule (WittVector p k) N, ((∀ n ∈ L, θ n = 0) → (Module.finrank k U : ℕ∞) ≤ Module.length (WittVector p k) (N ⧸ L)) ∧ ((∀ n, n ∈ L ↔ θ n = 0) → Module.length (WittVector p k) (N ⧸ L) = Module.finrank k U) := by
  first | exact @GlobalTheory.Dieu.length_ge_finrank_of_semilinear_surj | exact GlobalTheory.Dieu.length_ge_finrank_of_semilinear_surj | (intros; apply GlobalTheory.Dieu.length_ge_finrank_of_semilinear_surj <;> assumption)
end _root_.GlobalTheory.T
