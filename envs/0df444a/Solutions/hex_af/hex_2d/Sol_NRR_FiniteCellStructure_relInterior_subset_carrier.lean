-- Prove2me | solution 1 for NRR.FiniteCellStructure.relInterior_subset_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:43:23.403195+00:00
-- url     : https://prove2.me/submissions/be72755f-ac3b-43f5-8f0b-ce0f047f875d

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
    P.relInterior c ⊆ P.carrier c := by
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, rfl⟩
end NRR.FiniteCellStructure
