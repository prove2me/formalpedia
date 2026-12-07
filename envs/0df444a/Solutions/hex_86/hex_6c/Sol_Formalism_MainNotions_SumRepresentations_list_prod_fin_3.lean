-- Prove2me | solution 3 for Formalism.MainNotions.SumRepresentations.list_prod_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:08.069296+00:00
-- url     : https://prove2.me/submissions/3414e194-ef41-46ac-a436-00880fef1c49

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
theorem solution {M α : Type} [CommMonoid M] (l : List α) (F : α → M) :
    (l.map F).prod = ∏ j : Fin l.length, F (l.get j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
