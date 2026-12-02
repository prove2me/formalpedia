-- Prove2me | solution 1 for Besicovitch.IsEndpointPair.endpointBalanceResidual_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:51.736143+00:00
-- url     : https://prove2.me/submissions/8d0fa783-5e07-4423-b3d2-6ca6a363f779

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_05.hex_05.Thm_Besicovitch_IsEndpointPair_radicands_pos

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPair
theorem _root_.solution {c B : ℝ}
    (h : IsEndpointPair c B) : endpointBalanceResidual c B = 0 := by
  let D := 4 * c ^ 2 - 2 * c - B
  let b := (2 * B - 3 * c ^ 2 + 2 * c - 1) / (c + 1)
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - c ^ 2
  let A := Real.sqrt A2
  let C := Real.sqrt C2
  let R := 3 * c * b + c ^ 2 - 1
  have hA2 : 0 ≤ A2 := by
    dsimp [A2]
    exact h.radicands_pos.1.le
  have hC2 : 0 ≤ C2 := by
    dsimp [C2, D]
    exact h.radicands_pos.2.le
  have hA : A ^ 2 = A2 := by
    simpa [A] using Real.sq_sqrt hA2
  have hC : C ^ 2 = C2 := by
    simpa [C] using Real.sq_sqrt hC2
  have hR : A + C = R := by
    simpa only [IsEndpointPair, D, b, A2, C2, A, C, R] using h.2.2.2.2.1
  change (R ^ 2 - A2 - C2) ^ 2 - 4 * A2 * C2 = 0
  rw [← hA, ← hC, ← hR]
  ring
end IsEndpointPair
end Besicovitch
