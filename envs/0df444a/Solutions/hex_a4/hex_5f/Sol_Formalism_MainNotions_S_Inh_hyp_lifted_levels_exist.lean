-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyp_lifted_levels_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:29.54245+00:00
-- url     : https://prove2.me/submissions/1ae1eba8-a7b4-4c79-ba4a-0415f51e3ebf

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_f8.hex_7a.Thm_Formalism_MainNotions_S_Inh_level_from_representations_standard
import Theorems.hex_ca.hex_40.Thm_Formalism_MainNotions_S_Inh_character_power_is_hc_type_U1
import Theorems.hex_40.hex_6c.Thm_Formalism_MainNotions_S_Inh_cut_condition_zero_four
import Theorems.hex_97.hex_b4.Thm_Formalism_MainNotions_S_Inh_level_from_reps_compatible
import Theorems.hex_29.hex_de.Thm_Formalism_MainNotions_S_Inh_level_from_reps_hyp_lift_rank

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
theorem _root_.solution (r : ℕ) : ∃ (L : Lev) (pb : Mat L.k0 (L.r + 1) → (L.Wp →L[ℂ] L.Wp))
    (pb' : Mat L.k0 (L.r + 1) → (L.Wq →L[ℂ] L.Wq)) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ),
    L.r = r ∧ L.Std ∧ L.Compat pb pb' ∧ HypC (L.up pb pb') u u' I :=
  ⟨rankOneLevel r 0 4, _, _, _, _, _, rfl, level_from_representations_standard _ _ _ _ _ _, level_from_reps_compatible 0 r ℂ ℂ _ _,
    level_from_reps_hyp_lift_rank 0 r ℂ ℂ _ _ _ _ _ (character_power_is_hc_type_U1 0) (character_power_is_hc_type_U1 4) (fun _ => ⟨-4, by norm_num⟩) cut_condition_zero_four
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩⟩
end Formalism.MainNotions.S.Inh
