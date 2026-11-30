-- Prove2me | solution 1 for GlobalTheory.T.dense_rationals_plus_single_place_adeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:58:36.388436+00:00
-- url     : https://prove2.me/submissions/c4966250-b684-4404-a779-b0ea5a209e50

import Mathlib
import Definitions.hex_16.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdeles
import Definitions.hex_c9.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdelesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_29.hex_66.Thm_GlobalTheory_CompanionTheory_AddSA_dense_add_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (w : NumberField.InfinitePlace F), Dense ((Set.range (algebraMap F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F))) + {a : NumberField.AdeleRing (NumberField.RingOfIntegers F) F | a.2 = 0 ∧ ∀ w', w' ≠ w → a.1 w' = 0}) := by
  first | exact @GlobalTheory.CompanionTheory.AddSA.dense_add_place | exact GlobalTheory.CompanionTheory.AddSA.dense_add_place | (intros; apply GlobalTheory.CompanionTheory.AddSA.dense_add_place <;> assumption)
end _root_.GlobalTheory.T
