-- Prove2me | solution 1 for GlobalTheory.invariant_iff_dualContraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:36:33.186898+00:00
-- url     : https://prove2.me/submissions/c959f698-26ab-4435-8d00-7a53468023b0

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_65.hex_5c.Thm_GlobalTheory_mem_coactionWeightSpace_iff_dualContraction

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
variable {R H M : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [AddCommGroup M] [Module R M]
namespace GlobalTheory
theorem _root_.solution {ρ : M →ₗ[R] M ⊗[R] H} {m : M} :
    ρ m = m ⊗ₜ 1 ↔ ∀ w : CartierDual R H, dualContraction ρ w m = w 1 • m :=
  mem_coactionWeightSpace_iff_dualContraction
end GlobalTheory
