-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.nmF_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:54:25.79017+00:00
-- url     : https://prove2.me/submissions/0866a48e-f986-491a-bf21-9e62dd10a798

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_4c.hex_ae.Thm_Formalism_L2_Col_RamFun_nmF_comm_trl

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution (i j : ι) : Commute (nmF K M (G := G) i) (nmF K M (G := G) j) :=
  Commute.sum_left _ _ _ fun _ _ => (nmF_comm_trl j _).symm
end Formalism.L2.Col.RamFun
