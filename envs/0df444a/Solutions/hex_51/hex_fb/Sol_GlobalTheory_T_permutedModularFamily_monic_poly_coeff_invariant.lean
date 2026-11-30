-- Prove2me | solution 1 for GlobalTheory.T.permutedModularFamily_monic_poly_coeff_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:56.364566+00:00
-- url     : https://prove2.me/submissions/daafc4aa-83dc-4936-b942-5c1b0709dff5

import Mathlib
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PermutedModularFamilyMonicPolyCoeffInvariant
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_5e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PermutedModularFamilyMonicPolyCoeffInvariantStatement
import Theorems.hex_c8.hex_10.Thm_GlobalTheory_QFam_minpoly_coeff_invariant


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (act : ι → SL(2, ℤ) → ι) (k N : ℕ) (F : ι → ℍ → ℂ) (R : Subring ℂ), 0 < N → ActBij act → IsFam act k F → (∀ i, QAll (· ∈ R) N (F i)) → ∃ s : Fin (Fintype.card ι) → ℍ → ℂ, (∀ j : Fin (Fintype.card ι), (∀ γ : SL(2, ℤ), s j ∣[((k * (Fintype.card ι - j) : ℕ) : ℤ)] γ = s j) ∧ QAll (· ∈ R) N (s j)) ∧ ∀ i τ, F i τ ^ Fintype.card ι + ∑ j, s j τ * F i τ ^ (j : ℕ) = 0 := by
  first | exact @GlobalTheory.QFam.minpoly_coeff_invariant | exact GlobalTheory.QFam.minpoly_coeff_invariant | (intros; apply GlobalTheory.QFam.minpoly_coeff_invariant <;> assumption)
end _root_.GlobalTheory.T
