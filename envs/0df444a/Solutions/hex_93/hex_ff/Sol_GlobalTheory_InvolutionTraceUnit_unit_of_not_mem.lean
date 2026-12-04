-- Prove2me | solution 1 for GlobalTheory.InvolutionTraceUnit.unit_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:03:08.774644+00:00
-- url     : https://prove2.me/submissions/28da3d6f-c537-4231-9bf9-1f6ac734dc98

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
namespace GlobalTheory.InvolutionTraceUnit
theorem _root_.solution {a : O} (ha : a ∉ maximalIdeal O) : IsUnit a := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at ha
  exact not_not.1 ha
end GlobalTheory.InvolutionTraceUnit
