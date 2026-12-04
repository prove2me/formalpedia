-- Prove2me | solution 1 for GlobalTheory.T.perfectProjection_natural_idempotent_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:20.597848+00:00
-- url     : https://prove2.me/submissions/fcd85179-7fe3-4e87-823b-4f2ebb485c29

import Mathlib
import Definitions.hex_09.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectProjectionNaturalIdempotentReduced
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_76.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectProjectionNaturalIdempotentReducedStatement
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_PerfectProj_natural_idempotent_reduced


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (A B : Type) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Module.Finite k B] (π : A →ₐ[k] A) (π' : B →ₐ[k] B), ((∀ a : A, IsNilpotent (a - π a)) ∧ ∀ a : A, ∃ b : A, π a = π b ^ p) → ((∀ a : B, IsNilpotent (a - π' a)) ∧ ∀ a : B, ∃ b : B, π' a = π' b ^ p) → (∀ (f : A →ₐ[k] B) (a : A), f (π a) = π' (f a)) ∧ (∀ b, π' (π' b) = π' b) ∧ ∀ b, IsNilpotent (π' b) → π' b = 0 := by
  first | exact @GlobalTheory.PerfectProj.natural_idempotent_reduced | exact GlobalTheory.PerfectProj.natural_idempotent_reduced | (intros; apply GlobalTheory.PerfectProj.natural_idempotent_reduced <;> assumption)
end _root_.GlobalTheory.T
