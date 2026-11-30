-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.lifts_mod_const_of_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:39:51.645869+00:00
-- url     : https://prove2.me/submissions/68ed652e-6f13-45c3-a26b-c8f949209383

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_46.hex_b2.Thm_Formalism_ExponentWindows_E_CL_lifts_mod_const_of_no_down
import Theorems.hex_91.hex_19.Thm_Formalism_ExponentWindows_E_CL_lifts_mod_const_of_one_down
import Theorems.hex_dc.hex_26.Thm_Formalism_ExponentWindows_E_CL_lifts_mod_const_of_down_up
import Theorems.hex_de.hex_8e.Thm_Formalism_ExponentWindows_E_CL_lifts_mod_const_of_down_down
import Theorems.hex_9e.hex_28.Thm_Formalism_ExponentWindows_E_CL_lifts_mod_const_of_up_down

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.CL
theorem _root_.solution : ConstLiftOf :=
  ⟨lifts_mod_const_of_no_down, lifts_mod_const_of_one_down, lifts_mod_const_of_down_up, lifts_mod_const_of_down_down, lifts_mod_const_of_up_down⟩
end Formalism.ExponentWindows.E.CL
