-- Prove2me | solution 1 for BarbaEhlichWojtas.t21_hadamard_core_sign_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:52:52.175806+00:00
-- url     : https://prove2.me/submissions/c36563ac-eaa9-4d88-b50a-722ced75d5c1

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (r : Int) (hr : r ≥ 1) :
    2 * r - 1 > 0 ∧ 2 * r * r + r - 1 > 0 := by
  have h2r : 2 * r ≥ 2 := by omega
  have hsq : (2 * r) * r ≥ 2 * 1 := Int.mul_le_mul h2r hr (by decide) (by omega)
  refine ⟨by omega, by omega⟩
