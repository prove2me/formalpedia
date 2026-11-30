-- Prove2me | solution 1 for NRR.FiniteCellStructure.isCompact_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:43:24.342768+00:00
-- url     : https://prove2.me/submissions/aec58381-2f8d-4d98-8d60-2f7498af24ce

import Mathlib
import Definitions.hex_ae.hex_3e.Def_NRR_PrimeModel
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells

set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.FiniteCellStructure
variable {X : Type*} [TopologicalSpace X]
namespace NRR.FiniteCellStructure
theorem _root_.solution (P : FiniteCellStructure X) (c : P.Cell) :
    IsCompact (P.carrier c) :=
  P.isCompact_range c
end NRR.FiniteCellStructure
