-- Prove2me | solution 1 for GlobalTheory.LFun.IntPtsUnitary.coe_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:06:47.336062+00:00
-- url     : https://prove2.me/submissions/4b74cb19-b540-4518-8466-912e7661098c

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Theorems.hex_36.hex_14.Thm_Formalism_UG_P_cartan_entries_of_mem
import Theorems.hex_ca.hex_b0.Thm_Formalism_UG_P_cartan_mem_of_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.IntPtsUnitary
variable {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L] {n : Type} [Fintype n] [DecidableEq n]
omit [TopologicalSpace L] [IsTopologicalRing L]
namespace GlobalTheory.LFun.IntPtsUnitary
theorem _root_.solution (O : Subring L) : (GLint n O : Set (GL n L)) =
    {g : GL n L | ∀ i j, (g : Matrix n n L) i j ∈ O} ∩ {g : GL n L | ∀ i j, ((g⁻¹ : GL n L) : Matrix n n L) i j ∈ O} :=
  Set.ext fun g => ⟨fun h => ⟨P.cartan_entries_of_mem O g h, P.cartan_entries_of_mem O _ (inv_mem h)⟩,
    fun h => P.cartan_mem_of_entries O g h.1 h.2⟩
end GlobalTheory.LFun.IntPtsUnitary
