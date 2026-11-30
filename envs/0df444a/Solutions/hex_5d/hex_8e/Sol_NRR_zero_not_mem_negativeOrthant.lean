-- Prove2me | solution 1 for NRR.zero_not_mem_negativeOrthant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:28:39.345367+00:00
-- url     : https://prove2.me/submissions/ef802c17-a67b-4b1d-b88e-80f31854e5b4

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
namespace NRR
theorem _root_.solution (hp : Nat.Prime p) :
    (0 : Fin p → ℝ) ∉ negativeOrthant p := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (h ⟨0, hp.pos⟩)
end NRR
