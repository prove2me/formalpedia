-- Prove2me | solution 2 for Formalism.MainNotions.SumRepresentations.list_sum_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:16.650038+00:00
-- url     : https://prove2.me/submissions/c5d73bc0-f18e-4008-867d-9f24696fa812

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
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
theorem solution {M α : Type} [AddCommMonoid M] (l : List α) (F : α → M) :
    (l.map F).sum = ∑ j : Fin l.length, F (l.get j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
