-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.nmF_mem_offAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:39:07.138229+00:00
-- url     : https://prove2.me/submissions/b690392c-d303-4c96-9a90-73e2312a21b4

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank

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
theorem _root_.solution {i j : ι} (h : j ≠ i) : nmF K M (G := G) j ∈ offAlg K G M i := by
  unfold nmF
  exact Submodule.sum_mem _ fun g _ =>
    Submodule.subset_span ⟨Pi.mulSingle j g, Pi.mulSingle_eq_of_ne h.symm g, rfl⟩
end Formalism.L2.Col.RamFun
