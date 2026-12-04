-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.nmF_comm_trl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:06.468296+00:00
-- url     : https://prove2.me/submissions/cab64d5d-0ba2-419b-874f-854a8e99b628

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_d9.hex_a8.Thm_Formalism_L2_Col_RamFun_trl_comm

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
theorem _root_.solution (i : ι) (b : ∀ i, G i) : Commute (nmF K M (G := G) i) (trl K M b) :=
  Commute.sum_left _ _ _ fun _ _ => trl_comm _ _
end Formalism.L2.Col.RamFun
