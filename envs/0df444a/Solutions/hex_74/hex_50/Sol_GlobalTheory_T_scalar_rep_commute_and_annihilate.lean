-- Prove2me | solution 1 for GlobalTheory.T.scalar_rep_commute_and_annihilate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:09.600296+00:00
-- url     : https://prove2.me/submissions/49b35a99-6ae0-43ba-b030-e830620a2f3f

import Mathlib
import Definitions.hex_b7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarRepCommuteAndAnnihilate
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_d0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarRepCommuteAndAnnihilateStatement
import Theorems.hex_bf.hex_c5.Thm_GlobalTheory_action_commute_and_killed_by_polynomials


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ) (R : Type) [CommRing R] [Algebra R Λ] (φ : R →+* O) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (∀ c : R, ρ (algebraMap R Λ c) = φ c • (1 : Matrix (Fin h) (Fin h) O)) → (∀ a b : Λ, Commute (Matrix.toLin' ((ρ a).map (algebraMap O C))) (Matrix.toLin' ((ρ b).map (algebraMap O C)))) ∧ ∀ (a : Λ) (f : Polynomial R), Polynomial.aeval a f = 0 → Polynomial.aeval (Matrix.toLin' ((ρ a).map (algebraMap O C))) (f.map ((algebraMap O C).comp φ)) = 0 := by
  first | exact @GlobalTheory.action_commute_and_killed_by_polynomials | exact GlobalTheory.action_commute_and_killed_by_polynomials | (intros; apply GlobalTheory.action_commute_and_killed_by_polynomials <;> assumption)
end _root_.GlobalTheory.T
