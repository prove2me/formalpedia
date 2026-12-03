-- Prove2me | solution 1 for Formalism.L2.Col.cast_t_add_one_div_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:44.419714+00:00
-- url     : https://prove2.me/submissions/390a7c0a-a123-4add-855c-211c487df267

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
namespace Formalism.L2.Col
theorem _root_.solution (R : Ranks) : (((R.t + 1) / 2 : ℕ) : ℚ) = ((R.t : ℚ) + 1) / 2 := by
  obtain ⟨s, hs⟩ := R.t_odd
  rw [hs, show (2 * s + 1 + 1) / 2 = s + 1 by omega]
  push_cast
  ring
end Formalism.L2.Col
