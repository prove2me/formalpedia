-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.tie_idTerm_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:21:52.301171+00:00
-- url     : https://prove2.me/submissions/a9a27a5b-29d9-4a1a-8acc-ef3a02b9f8e1

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Theorems.hex_f5.hex_f9.Thm_Formalism_MainNotions_S_Inh_admissible_flag_refl
import Theorems.hex_52.hex_b4.Thm_Formalism_MainNotions_S_Inh_tie_pair_self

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
theorem _root_.solution (D : D7) (Λ : Submodule (𝓞 D.host.E) (hS D).V) {T : D.host.E}
    (F : LFlag (hS D) D.R.rS T) (h : FixedHyp D Λ F) :
    IsLift Λ F ∧ IsAdmissible Λ (gS D) F F ∧ IsFixedConv Λ (gS D) F ∧
      IsPair Λ F F F (LinearEquiv.refl _ _) (gS D) := by
  unfold FixedHyp at h
  obtain ⟨-, -, h3, h4⟩ := h
  exact ⟨h3, admissible_flag_refl Λ (gS D) F, h4, tie_pair_self Λ (gS D) F F⟩
end Formalism.MainNotions.S.Inh
