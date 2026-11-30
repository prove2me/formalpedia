-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Desc.trace_mem_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:59:58.328619+00:00
-- url     : https://prove2.me/submissions/1c4e7b74-1294-490d-98a7-5779e3b937cb

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_19.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLatticesIdempotentPositionBoundedStatement
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeIdempotentPositionInvolutionStableStatement
import Definitions.hex_a8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteStableLatticesDifferenceTermNeZero
import Theorems.hex_2c.hex_e5.Thm_P2M_GlobalTheory_UnitLemma_Desc_isIntegral_trace_of_isIntegral__f4bd8b2c2ba8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open GlobalTheory.UnitLemma Polynomial Classical
variable {K : UQ} (B : InvAlg K)
namespace GlobalTheory.UnitLemma.Desc
theorem _root_.solution (x : B.A) (hx : IsIntegral K.O x) :
    Algebra.trace K.E B.A x ∈ (algebraMap K.O K.E).range :=
  IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_trace_of_isIntegral' K.O K.E B.A x hx)
end GlobalTheory.UnitLemma.Desc
