-- Prove2me | solution 1 for GlobalTheory.CycRing.Inv.of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:52:51.624135+00:00
-- url     : https://prove2.me/submissions/23a22c29-5620-4944-81c4-2b53f4a04de7

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Theorems.hex_c1.hex_a7.Thm_GlobalTheory_CycRing_inv_trace
import Theorems.hex_80.hex_19.Thm_GlobalTheory_CycRing_trace_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.CycRing
namespace Inv
theorem _root_.solution {b : k⟦X⟧} (h : Inv l (trace k l 1 * b)) : Inv l b := fun z hz => by
  have := h z hz
  rw [map_mul, inv_trace 1 z hz] at this
  exact mul_left_cancel₀ trace_ne this
end Inv
end GlobalTheory.CycRing
