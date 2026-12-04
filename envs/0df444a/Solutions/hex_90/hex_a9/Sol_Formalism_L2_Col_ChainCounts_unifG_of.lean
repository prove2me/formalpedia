-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.unifG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:04:40.615219+00:00
-- url     : https://prove2.me/submissions/3b61a415-2741-4126-b63e-a80aa20a2024

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_44.hex_5f.Thm_Formalism_L2_Col_ChainCounts_unifAt_of_not_mem_sq
import Theorems.hex_a7.hex_38.Thm_Formalism_L2_Col_ChainCounts_g_not_mem_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) : UnifG Pr := by
  intro P hP
  apply unifAt_of_not_mem_sq
  unfold qOf
  rcases Finset.mem_union.1 hP with h | h
  · rw [hPr.vG_norm 0 P h]
    exact g_not_mem_sq hX hPr 0 h
  · rw [hPr.vG_norm 1 P h]
    exact g_not_mem_sq hX hPr 1 h
end Formalism.L2.Col.ChainCounts
