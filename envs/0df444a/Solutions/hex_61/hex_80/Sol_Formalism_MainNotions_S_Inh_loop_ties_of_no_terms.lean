-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.loop_ties_of_no_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:22:55.312441+00:00
-- url     : https://prove2.me/submissions/03199eec-3eee-44cf-8339-118e542d0d48

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Theorems.hex_f0.hex_24.Thm_Formalism_MainNotions_S_Inh_tie_termTie_of_noTerms
import Theorems.hex_27.hex_fe.Thm_Formalism_MainNotions_S_Inh_tie_loopTie_of_noTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (Cn : ℝ) (h : ∀ u u', IsEmpty (D.s.Term u u'))
    (hR : ∀ u, tie_HRows D u) (hA : ∀ u u', tie_HAmp D large₂ u u' Cn) : Nonempty (Formalism.MainNotions.UniformConstantsAndStatements.Ties D large₂ Cn) := by
  obtain ⟨X⟩ := tie_termTie_of_noTerms D h
  exact ⟨⟨X, fun u u' => (tie_loopTie_of_noTerms D large₂ X u u' Cn (h u u') (hR u) (hA u u')).some⟩⟩
end Formalism.MainNotions.S.Inh
