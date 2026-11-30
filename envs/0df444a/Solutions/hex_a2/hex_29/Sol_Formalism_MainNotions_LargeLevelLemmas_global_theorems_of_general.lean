-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.global_theorems_of_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:15:42.716085+00:00
-- url     : https://prove2.me/submissions/02b54cda-8cbe-41c0-96c8-46465234f267

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Theorems.hex_cd.hex_d6.Thm_Formalism_MainNotions_LargeLevelLemmas_positive_case_of_general
import Theorems.hex_ba.hex_ac.Thm_Formalism_MainNotions_LargeLevelLemmas_endomorphism_bound_at_good_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7}
namespace Formalism.MainNotions.LargeLevelLemmas
theorem _root_.solution (h : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Stmt D) : Stmt D :=
  ⟨positive_case_of_general h.1, endomorphism_bound_at_good_points h.2⟩
end Formalism.MainNotions.LargeLevelLemmas
