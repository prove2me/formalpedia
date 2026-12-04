-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.nmF_comm_eF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:24.455514+00:00
-- url     : https://prove2.me/submissions/9d6a92e8-008c-4413-a722-3a7c0f5695f1

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_89.hex_7c.Thm_Formalism_L2_Col_RamFun_nmF_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution (i j : ι) : Commute (nmF K M (G := G) i) (eF K G M j) :=
  (Commute.one_right _).sub_right ((nmF_comm i j).smul_right _)
end Formalism.L2.Col.RamFun
