-- Prove2me | solution 1 for Formalism.ExponentWindows.G.level_hypotheses_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:13:33.78207+00:00
-- url     : https://prove2.me/submissions/df3857ee-f6a2-489d-ad7f-bdf8b4cd38ee

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_db.hex_ff.Thm_Formalism_ExponentWindows_G_reduction_degree_holds
import Theorems.hex_fd.hex_d8.Thm_Formalism_ExponentWindows_G_graded_third_clause_holds
import Theorems.hex_7b.hex_c4.Thm_Formalism_ExponentWindows_G_constant_term_second_form
import Theorems.hex_56.hex_af.Thm_Formalism_ExponentWindows_G_constant_term_fourth_form
import Theorems.hex_87.hex_91.Thm_Formalism_ExponentWindows_G_descent_fixed_points_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
namespace Formalism.ExponentWindows.G
theorem _root_.solution : LevelHypsOf := ⟨reduction_degree_holds, graded_third_clause_holds, constant_term_second_form, constant_term_fourth_form, descent_fixed_points_holds⟩
end Formalism.ExponentWindows.G
