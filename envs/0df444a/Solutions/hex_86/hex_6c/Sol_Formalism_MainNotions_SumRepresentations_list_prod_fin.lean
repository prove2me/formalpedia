-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.list_prod_fin
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:37:47.527172+00:00
-- url     : https://prove2.me/submissions/b26555b4-115f-4156-a74e-b356ee8e0c79

import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Mathlib.Tactic
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
set_option maxHeartbeats 1000000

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
theorem _root_.solution {M α : Type} [CommMonoid M] (l : List α) (F : α → M) :
    (l.map F).prod = ∏ j : Fin l.length, F (l.get j)  := by
  first
    | (induction l with
       | nil => simp
       | cons a t ih =>
         rw [List.map_cons, List.prod_cons, ih, Fin.prod_univ_succ]; simp)
    | exact?

