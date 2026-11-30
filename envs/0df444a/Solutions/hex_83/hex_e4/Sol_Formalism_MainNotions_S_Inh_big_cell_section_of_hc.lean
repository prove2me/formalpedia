-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.big_cell_section_of_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:41:01.050129+00:00
-- url     : https://prove2.me/submissions/6c346969-b8ff-4812-b707-1932dea10482

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_22.hex_07.Thm_Formalism_MainNotions_S_Inh_big_cell_section_exists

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
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (hT : 0 < L.T) (hT' : 0 < L.T') (h : L.HC u u') :
    ∃ μsec, IsSection (L.k0 + 1) L.r L.z L.z' μsec :=
  big_cell_section_exists L.k0 L.r L.z L.z' hT hT' (h.1.imp fun _ hg => hg.1) (h.2.1.imp fun _ hg => hg.1)
end Formalism.MainNotions.S.Inh
