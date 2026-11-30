-- Prove2me | solution 1 for Formalism.BasicNotions.f_le_r_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:41.419824+00:00
-- url     : https://prove2.me/submissions/654e7a85-bb57-4d29-a795-108c1867c2fa

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open LevelStarExponents
namespace Formalism.BasicNotions
theorem _root_.solution (R : Ranks) : R.f ≤ R.r ^ 2 := by
  have h1 := R.f_le_k
  have h2 := R.two_le_m
  have h3 : R.k ≤ R.r := by unfold Ranks.r; omega
  have h4 : R.r ≤ R.r ^ 2 := Nat.le_self_pow (by norm_num) _
  have h5 : R.f = 2 * R.ord := rfl
  omega
end Formalism.BasicNotions
