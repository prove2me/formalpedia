-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.eFr_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:31:36.505527+00:00
-- url     : https://prove2.me/submissions/16a9d681-fce8-4637-9f1c-3a9e3d3065ca

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_38.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_zero_le_eFr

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution [NeZero r] (hV : F.Valid L₁ N₁) : StrictMono (eFr F) := by
  exact strictMono_int_of_lt_succ fun j => lt_of_lt_of_le (hV.2.2.2.1 j) (fr_zero_le_eFr hV (j + 1))
end Formalism.MainNotions.SelectionLemmas.Pf
