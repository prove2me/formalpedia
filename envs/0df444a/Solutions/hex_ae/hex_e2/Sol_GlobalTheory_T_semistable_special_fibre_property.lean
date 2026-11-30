-- Prove2me | solution 1 for GlobalTheory.T.semistable_special_fibre_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:17.361471+00:00
-- url     : https://prove2.me/submissions/8a855e92-4765-4151-9846-30c360a3ff1e

import Mathlib
import Definitions.hex_4c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibreProperty
import Definitions.hex_bb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibrePropertyStatement
import Theorems.hex_1e.hex_93.Thm_GlobalTheory_CompanionTheory_SemistableSpecial_special_fibre_isReduced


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (m r : ℕ), 1 ≤ r → r ≤ m → IsReduced ((MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ}) ⧸ Ideal.span {algebraMap O (MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ}) ϖ}) := by
  first | exact @GlobalTheory.CompanionTheory.SemistableSpecial.special_fibre_isReduced | exact GlobalTheory.CompanionTheory.SemistableSpecial.special_fibre_isReduced | (intros; apply GlobalTheory.CompanionTheory.SemistableSpecial.special_fibre_isReduced <;> assumption)
end _root_.GlobalTheory.T
