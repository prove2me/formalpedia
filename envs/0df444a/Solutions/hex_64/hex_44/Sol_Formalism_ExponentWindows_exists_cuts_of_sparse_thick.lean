-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_cuts_of_sparse_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:05:20.30705+00:00
-- url     : https://prove2.me/submissions/e24bc025-95e4-4f36-bc07-f9f768adce7c

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_3a.hex_95.Thm_Formalism_ExponentWindows_cuts_clauses
import Theorems.hex_72.hex_66.Thm_Formalism_ExponentWindows_exists_cut_set

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
namespace Formalism.ExponentWindows
theorem _root_.solution : CutPlace := by
  intro n j _ thick _ hj hn H
  obtain ⟨S, hne, hgood, hend, hpred⟩ := exists_cut_set hj hn H
  exact cuts_clauses H S hne hgood hend hpred
end Formalism.ExponentWindows
