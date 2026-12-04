-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.isProj_eL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:21:26.183355+00:00
-- url     : https://prove2.me/submissions/4d29fc7d-59d1-4bf5-ae76-dd7713f7a08a

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_94.hex_9b.Thm_Formalism_L2_Col_RamFun_nmF_mul_eL
import Theorems.hex_c5.hex_c2.Thm_Formalism_L2_Col_RamFun_eL_fix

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
variable [FiniteDimensional K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution : LinearMap.IsProj (ramFun K G M) (eL K G M Finset.univ.toList) where
  map_mem F := by
    refine (Submodule.mem_iInf _).2 fun i => ?_
    show nmF K M i (eL K G M Finset.univ.toList F) = 0
    rw [← Module.End.mul_apply, nmF_mul_eL (Finset.mem_toList.2 (Finset.mem_univ i))]
    rfl
  map_id F hF := eL_fix hF _
end Formalism.L2.Col.RamFun
