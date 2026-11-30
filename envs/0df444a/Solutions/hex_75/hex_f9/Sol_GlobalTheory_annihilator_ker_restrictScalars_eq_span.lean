-- Prove2me | solution 1 for GlobalTheory.annihilator_ker_restrictScalars_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:19:59.25805+00:00
-- url     : https://prove2.me/submissions/e9618f1e-b557-423d-bd37-044370cf8e0b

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
    (RingHom.ker ε).annihilator.restrictScalars R = R ∙ e := by
  refine le_antisymm (fun Λ hΛ => Submodule.mem_span_singleton.2 ⟨ε Λ, ?_⟩)
    ((Submodule.span_singleton_le_iff_mem _ _).2 he)
  exact (eq_smul_of_mem_annihilator_ker he he1 hΛ).symm
end GlobalTheory
