-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyp_level_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:28.671329+00:00
-- url     : https://prove2.me/submissions/a1cfe244-327e-4bd1-85a1-6e2e59a068ba

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_cd.hex_d5.Thm_Formalism_MainNotions_S_Inh_hyp_rank_one_level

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
theorem _root_.solution (r : ℕ) : ∃ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ), L.r = r ∧ HypC L u u' I :=
  ⟨rankOneLevel r 0 4, _, _, _, rfl, hyp_rank_one_level r⟩
end Formalism.MainNotions.S.Inh
