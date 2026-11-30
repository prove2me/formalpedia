-- Prove2me | solution 1 for GlobalTheory.T.ambientType_conjugatePlace_at_splitPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:09:47.076591+00:00
-- url     : https://prove2.me/submissions/9ac75e03-d47d-4ddb-ba63-1ad2a99ae882

import Mathlib
import Definitions.hex_2e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientTypeConjugatePlaceAtSplitPrime
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_b1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientTypeConjugatePlaceAtSplitPrimeStatement
import Theorems.hex_11.hex_5b.Thm_GlobalTheory_TypeConjSplit_ambTypeD_of_splitRow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (ep : Bool), GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes.SplitRowPrime D.host (D.nd.l i) → EmbeddingTypes.ambTypeD (D := D) i ep := by
  first | exact @GlobalTheory.TypeConjSplit.ambTypeD_of_splitRow | exact GlobalTheory.TypeConjSplit.ambTypeD_of_splitRow | (intros; apply GlobalTheory.TypeConjSplit.ambTypeD_of_splitRow <;> assumption)
end _root_.GlobalTheory.T
