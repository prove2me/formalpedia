-- Prove2me | solution 1 for GlobalTheory.T.semistable_generic_fibre_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:09.38099+00:00
-- url     : https://prove2.me/submissions/5bd783d5-568e-4c5b-9806-cf933d28d90b

import Mathlib
import Definitions.hex_41.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalization
import Definitions.hex_53.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalizationStatement
import Theorems.hex_fb.hex_5a.Thm_GlobalTheory_CompanionTheory_Semistable_smooth_generic_fibre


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (m r : ℕ), 1 ≤ r → r ≤ m → ∀ (F : Type) [Field F] [Algebra O F] [IsLocalization.Away ϖ F], (IsLocalization.Away.map F (Localization.Away (algebraMap O (MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ}) ϖ)) (algebraMap O (MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ})) ϖ).Smooth := by
  first | exact @GlobalTheory.CompanionTheory.Semistable.smooth_generic_fibre | exact GlobalTheory.CompanionTheory.Semistable.smooth_generic_fibre | (intros; apply GlobalTheory.CompanionTheory.Semistable.smooth_generic_fibre <;> assumption)
end _root_.GlobalTheory.T
