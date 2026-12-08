-- Prove2me | solution 3 for MohP3.mem_PsurfK_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:04.540515+00:00
-- url     : https://prove2.me/submissions/1e0ffd3f-4d24-4f8d-9856-d3ed5e0d3c98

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold PsurfK; try unfold sigmaK; first | tauto | simp_all | grind | aesop)
