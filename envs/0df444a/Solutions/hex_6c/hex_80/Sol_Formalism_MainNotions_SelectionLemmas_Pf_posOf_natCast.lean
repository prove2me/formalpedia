-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.posOf_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:11:57.842915+00:00
-- url     : https://prove2.me/submissions/1b468b79-441d-4b45-9907-7b89346a4996

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_c8.hex_8d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {n' : ℕ} [NeZero n'] (t : Fin n') : posOf n' (t.val : ℤ) = t := by
  apply Fin.ext
  have h := posOf_val n' (t.val : ℤ)
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast t.isLt)] at h
  exact_mod_cast h
end Formalism.MainNotions.SelectionLemmas.Pf
