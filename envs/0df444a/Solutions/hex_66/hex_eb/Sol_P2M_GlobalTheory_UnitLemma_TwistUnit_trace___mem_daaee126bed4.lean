-- Prove2me | solution 1 for P2M_GlobalTheory_UnitLemma_TwistUnit_trace___mem_daaee126bed4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:21:04.468776+00:00
-- url     : https://prove2.me/submissions/def28212-5cbe-48ba-b89b-870f60d68e5e

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_22.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitBasePointAdjoinTwistedSigmaStatement
import Definitions.hex_e2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAdjoinOfMulEqOne
import Theorems.hex_28.hex_99.Thm_P2M_GlobalTheory_UnitLemma_TwistUnit_trace___3993ddab228e
import Theorems.hex_b4.hex_ae.Thm_GlobalTheory_UnitLemma_TwistUnit_mem_range_c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.TwistUnit
open GlobalTheory.UnitLemma Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.TwistUnit
theorem _root_.solution (B : InvAlg K) (a : B.A) :
    Algebra.trace K.E B.A (B.σ a) ∈ (algebraMap K.O K.E).range ↔
      Algebra.trace K.E B.A a ∈ (algebraMap K.O K.E).range := by
  rw [trace_σ, mem_range_c]
end GlobalTheory.UnitLemma.TwistUnit
