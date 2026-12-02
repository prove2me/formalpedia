-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.freeLat_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:21:12.727159+00:00
-- url     : https://prove2.me/submissions/bfe0e277-93a8-494a-95a4-97ca122b4190

import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_23.hex_ac.Def_Lemmata_B1962s_FreeLat
import Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
import Theorems.hex_62.hex_35.Thm_Bl_ClearingDenominators_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_ca.hex_0f.Thm_Bl_FreeLattices_goal1
import Theorems.hex_ed.hex_5d.Thm_Bl_general_b_fact_left_alt_form_goal1
import Theorems.hex_01.hex_b7.Thm_Bl_general_b_fact_left_bis_form_goal1
import Theorems.hex_1b.hex_28.Thm_Bl_general_b_fact_left_version_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution : FreeLat := by
  first | exact Bl.FreeLattices.goal1 .. | (apply Bl.FreeLattices.goal1 <;> assumption) | (intros; apply Bl.FreeLattices.goal1 <;> assumption) | (apply @Bl.FreeLattices.goal1 <;> assumption) | (intros; apply @Bl.FreeLattices.goal1 <;> assumption) | (apply @Bl.FreeLattices.goal1 <;> first | assumption | infer_instance)
end Formalism.MainNotions.G.SymmetricFormBlocks
