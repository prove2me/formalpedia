-- Prove2me | solution 2 for MohP3.mem_PsurfK_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:51.038311+00:00
-- url     : https://prove2.me/submissions/63cbcb91-9d9d-445e-8a0d-288d2357d532

module
public import Definitions.hex_08.hex_01.Def_MohP3_GlobalK
public import Definitions.hex_a8.hex_f0.Def_MohP3_Ara
public import Definitions.hex_8c.hex_1e.Def_MohP3_HeightK
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
variable (k : Type*) [Field k] [CharZero k]
omit [CharZero k]
theorem solution {g : Rk k} : g ∈ PsurfK k ↔ sigmaK k g = 0 := by 
  exact Iff.rfl
