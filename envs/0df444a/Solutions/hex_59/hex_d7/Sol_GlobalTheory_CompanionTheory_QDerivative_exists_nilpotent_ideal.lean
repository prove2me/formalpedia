-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QDerivative.exists_nilpotent_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:34:08.150223+00:00
-- url     : https://prove2.me/submissions/b392fd69-285b-433e-9844-03265ddbca20

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_e
import Theorems.hex_c3.hex_45.Thm_GlobalTheory_CompanionTheory_QDerivative_raise_e
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.shift_e
attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.raise_e

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
namespace GlobalTheory.CompanionTheory.QDerivative
theorem _root_.solution (p q : B) (ν : ℕ → B) (hp : IsNilpotent p) (hq : IsNilpotent (q - 1))
    (hν : ∀ m, 2 ≤ m → IsNilpotent (ν m)) (hN : ∃ N, ∀ m, N ≤ m → ν m = 0) :
    ∃ J : Ideal B, IsNilpotent J ∧ p ∈ J ∧ q - 1 ∈ J ∧ ∀ m, 2 ≤ m → ν m ∈ J := by
  obtain ⟨N, hN⟩ := hN
  let S : Set B := {p, q - 1} ∪ ν '' {m | 2 ≤ m ∧ m < N}
  have hS : S.Finite :=
    (Set.toFinite _).union (((Set.finite_Iio N).subset fun m hm => hm.2).image ν)
  refine ⟨Ideal.span S, ?_, Ideal.subset_span (by simp [S]), Ideal.subset_span (by simp [S]), ?_⟩
  · rw [Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span hS), Ideal.span_le]
    rintro x (hx | ⟨m, hm, rfl⟩)
    · rcases hx with rfl | rfl
      · exact hp
      · exact hq
    · exact hν m hm.1
  · intro m hm
    by_cases hmN : m < N
    · exact Ideal.subset_span (Or.inr ⟨m, ⟨hm, hmN⟩, rfl⟩)
    · rw [hN m (not_lt.mp hmN)]
      exact Ideal.zero_mem _
end GlobalTheory.CompanionTheory.QDerivative
