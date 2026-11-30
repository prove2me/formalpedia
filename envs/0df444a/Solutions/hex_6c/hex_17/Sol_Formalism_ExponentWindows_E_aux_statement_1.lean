-- Prove2me | solution 1 for Formalism.ExponentWindows.E.aux_statement_1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:48.235187+00:00
-- url     : https://prove2.me/submissions/e853b8d6-30b7-4e24-a123-60cee0f8e1d3

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_b6.hex_8f.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_kapExp_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
namespace Formalism.ExponentWindows.E
theorem _root_.solution : KapOfKAP := by
  intro ℓ n Cu kd bb g G₀ Sz η hh kap ellmax a₀ hp hG hS hη hg hb hle hw hk c hc
  exact JumpSetWindowBounds.kapExp_le hp hG hS hη hg (fun s _ hs => hb _ hs) (hw c hc) (hle c hc) hk
end Formalism.ExponentWindows.E
