-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.cast_nV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:34.282064+00:00
-- url     : https://prove2.me/submissions/874a65d7-664d-439c-996c-539f56930985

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
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution : (R.nV : ℚ) = (R.k : ℚ) + R.m - 1 + R.t := by
  have hk3 := R.m_add_three_le_k
  unfold Ranks.nV Ranks.r
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ R.k + R.m)]
  push_cast
  ring
end Formalism.L2.Col.RowPar
