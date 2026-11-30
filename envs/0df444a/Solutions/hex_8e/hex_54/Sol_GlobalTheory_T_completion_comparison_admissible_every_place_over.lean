-- Prove2me | solution 1 for GlobalTheory.T.completion_comparison_admissible_every_place_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:27.657585+00:00
-- url     : https://prove2.me/submissions/fad66aa0-fa3b-460b-b4cb-6b58a5d22d69

import Mathlib
import Definitions.hex_3f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionComparisonAdmissibleEveryPlaceOver
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_e9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionComparisonAdmissibleEveryPlaceOverStatement
import Theorems.hex_d0.hex_d1.Thm_GlobalTheory_BridgeTie_localCoefficientCompatibility


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.LocalCoefficientCompatibility i := by
  first | exact @GlobalTheory.BridgeTie.localCoefficientCompatibility | exact GlobalTheory.BridgeTie.localCoefficientCompatibility | (intros; apply GlobalTheory.BridgeTie.localCoefficientCompatibility <;> assumption)
end _root_.GlobalTheory.T
