-- Prove2me | solution 1 for GlobalTheory.T.absIrr_distinct_constituents_after_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:39.966504+00:00
-- url     : https://prove2.me/submissions/9e7977c1-13d4-448d-9672-f407b1d4c897

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctConstituentsAfterExtension
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_31.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctConstituentsAfterExtensionStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_aa.Thm_GlobalTheory_absIrrDistinct_repK_of_oSplitAt_of_mapRep_distinct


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
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GlobalTheory.SplitCoef.OSplitAt D i → GoodR D.nd i r → ∀ (K' : Type) [Field K'] (f : Kf D.nd i →+* K'), (∀ x W₁ W₂, IsIrrSub (mapRep (f.comp (algebraMap (D.nd.O i) (Kf D.nd i))) (r x)) W₁ → IsIrrSub (mapRep (f.comp (algebraMap (D.nd.O i) (Kf D.nd i))) (r x)) W₂ → W₁ ⊓ W₂ = ⊥ → ¬ IsoSub (mapRep (f.comp (algebraMap (D.nd.O i) (Kf D.nd i))) (r x)) W₁ W₂) → ∀ x, AbsIrrDistinct (repK D.nd i r x) := by
  first | exact @GlobalTheory.absIrrDistinct_repK_of_oSplitAt_of_mapRep_distinct | exact GlobalTheory.absIrrDistinct_repK_of_oSplitAt_of_mapRep_distinct | (intros; apply GlobalTheory.absIrrDistinct_repK_of_oSplitAt_of_mapRep_distinct <;> assumption)
end _root_.GlobalTheory.T
