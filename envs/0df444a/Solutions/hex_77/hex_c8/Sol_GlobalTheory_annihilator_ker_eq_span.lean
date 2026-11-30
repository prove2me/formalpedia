-- Prove2me | solution 1 for GlobalTheory.annihilator_ker_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:57:15.76062+00:00
-- url     : https://prove2.me/submissions/de7cb4b9-14c0-42d2-a12b-2ba32d8e1396

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_eq_smul_of_mem_annihilator_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory
theorem _root_.solution {ε : A →ₐ[R] R} {e : A}
    (he : e ∈ (RingHom.ker ε).annihilator) (he1 : ε e = 1) :
    (RingHom.ker ε).annihilator = Ideal.span {e} := by
  refine le_antisymm (fun Λ hΛ => Ideal.mem_span_singleton'.2 ⟨algebraMap R A (ε Λ), ?_⟩)
    ((Ideal.span_singleton_le_iff_mem _).2 he)
  rw [← Algebra.smul_def, ← eq_smul_of_mem_annihilator_ker he he1 hΛ]
end GlobalTheory
