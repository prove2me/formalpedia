-- Prove2me | solution 1 for GlobalTheory.T.character_trivial_of_nonzero_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:28.280271+00:00
-- url     : https://prove2.me/submissions/b9b35c5b-7cd3-47a5-8311-5d81ea90708d

import Mathlib
import Definitions.hex_0b.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSum
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_fa.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSumStatement
import Theorems.hex_92.hex_8a.Thm_GlobalTheory_CompanionTheory_FiniteQuotientCharacter_eq_one_of_sum_representatives_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [AddCommGroup A] (T large₂ : AddSubgroup A) (R : Finset A) (χ : A → ℂ),
  (∀ a ∈ T, ∀ b ∈ T, χ (a + b) = χ a * χ b) → (∀ l ∈ large₂, l ∈ T ∧ χ l = 1) → (∀ r ∈ R, r ∈ T) →
  (∀ m ∈ T, ∃! r, r ∈ R ∧ ∃ l ∈ large₂, m = r + l) → (∑ r ∈ R, χ r) ≠ 0 → ∀ m ∈ T, χ m = 1 := by
  first | exact @GlobalTheory.CompanionTheory.FiniteQuotientCharacter.eq_one_of_sum_representatives_ne_zero | exact GlobalTheory.CompanionTheory.FiniteQuotientCharacter.eq_one_of_sum_representatives_ne_zero | (intros; apply GlobalTheory.CompanionTheory.FiniteQuotientCharacter.eq_one_of_sum_representatives_ne_zero <;> assumption)
end _root_.GlobalTheory.T
