-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:56:05.899587+00:00
-- url     : https://prove2.me/submissions/054f8440-8968-4824-ae02-3e9c7d5678e0

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Theorems.hex_f8.hex_57.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_everyMaximalFlagEncoded

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution (hp : Nat.Prime p) :
    Function.Bijective (toSimplex hp : Code p → Simplex p (p - 1)) :=
  ⟨toSimplex_injective hp, everyMaximalFlagEncoded hp⟩
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
