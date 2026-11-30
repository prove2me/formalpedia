-- Prove2me | solution 1 for NRR.PowerDiagram.powerDist_le_iff_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:29:13.128517+00:00
-- url     : https://prove2.me/submissions/4b6c01f9-bac8-4c4c-9c22-29eea7a21f86

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
attribute [local simp] NRR.Halfspace.mem_halfspace



set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (s : Fin n → E2) (w : Fin n → ℝ)
    (i j : Fin n) (x : E2) :
    powerDist s w i x ≤ powerDist s w j x ↔
      x ∈ NRR.Halfspace.of (sepNormal s i j) (sepOffset s w i j) := by
  rw [NRR.Halfspace.mem_halfspace]
  unfold powerDist sepNormal sepOffset
  rw [norm_sub_sq_real x (s i), norm_sub_sq_real x (s j), real_inner_smul_left,
    inner_sub_left, real_inner_comm (s i) x, real_inner_comm (s j) x]
  constructor <;> intro h <;> nlinarith [h]
end NRR.PowerDiagram
