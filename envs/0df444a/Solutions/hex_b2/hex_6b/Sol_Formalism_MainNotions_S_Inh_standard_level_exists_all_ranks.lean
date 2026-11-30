-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.standard_level_exists_all_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:22.316422+00:00
-- url     : https://prove2.me/submissions/5636d2a6-f88a-4878-98c4-cfeffcf65ded

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_f8.hex_7a.Thm_Formalism_MainNotions_S_Inh_level_from_representations_standard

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
theorem _root_.solution (k0 r : ℕ) : ∃ L : Lev, L.k0 = k0 ∧ L.r = r ∧ L.Std :=
  ⟨levelFromCompactRepresentations k0 r ℂ ℂ (fun _ => 0) (fun _ => 0), rfl, rfl, level_from_representations_standard _ _ _ _ _ _⟩
end Formalism.MainNotions.S.Inh
