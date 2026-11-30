-- Prove2me | solution 1 for GlobalTheory.T.polynomial_relation_passes_to_qExpansions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:35.656567+00:00
-- url     : https://prove2.me/submissions/f84597d1-1dfb-4d46-9d18-bc9728ae2f66

import Mathlib
import Definitions.hex_dc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolynomialRelationPassesToQExpansions
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_25.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolynomialRelationPassesToQExpansionsStatement
import Theorems.hex_2c.hex_58.Thm_GlobalTheory_QFam_polyRel_qSeries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N n : ℕ) (f : ℍ → ℂ) (b : ℕ → ℂ) (p : ℕ → ℍ → ℂ) (c : ℕ → ℕ → ℂ), 0 < N → HasQ N f b → (∀ i, HasQ N (p i) (c i)) → (∀ τ, ∑ i ∈ Finset.range (n + 1), p i τ * f τ ^ i = 0) → (∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (PowerSeries.mk (c i))).eval (PowerSeries.mk b) = 0 := by
  first | exact @GlobalTheory.QFam.polyRel_qSeries | exact GlobalTheory.QFam.polyRel_qSeries | (intros; apply GlobalTheory.QFam.polyRel_qSeries <;> assumption)
end _root_.GlobalTheory.T
