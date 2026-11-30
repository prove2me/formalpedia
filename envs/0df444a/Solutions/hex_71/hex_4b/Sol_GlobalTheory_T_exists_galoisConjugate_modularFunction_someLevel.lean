-- Prove2me | solution 1 for GlobalTheory.T.exists_galoisConjugate_modularFunction_someLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:27:14.273855+00:00
-- url     : https://prove2.me/submissions/716cb5b3-c317-4fd1-bb9f-c8615c5b6a07

import Mathlib
import Definitions.hex_c9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjugateModularFunctionSomeLevel
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjugateModularFunctionSomeLevelStatement
import Theorems.hex_59.hex_d6.Thm_GlobalTheory_FN_exists_conj_of_inR
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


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
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (s : Ω ≃+* Ω) (f : ℍ → ℂ), InR ε.range f → ∃ f' : ℍ → ℂ, InR ε.range f' ∧ ∀ h h' : HahnSeries ℚ Ω, IsExp ε f h → IsExp ε f' h' → ∀ r, h'.coeff r = s (h.coeff r) := by
  first | exact @GlobalTheory.FN.exists_conj_of_inR | exact GlobalTheory.FN.exists_conj_of_inR | (intros; apply GlobalTheory.FN.exists_conj_of_inR <;> assumption)
end _root_.GlobalTheory.T
