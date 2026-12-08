-- Prove2me | solution 3 for BSLambda.CertFamily.diagMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:19:08.947794+00:00
-- url     : https://prove2.me/submissions/bc83ed4b-f5c3-4fc7-9b89-01f6a9d85f5a

module
public import Definitions.hex_b4.hex_79.Def_LeanPool_BlockSpectralSensitivity_Spectral_GramClass
public import Definitions.hex_18.hex_85.Def_LeanPool_BlockSpectralSensitivity_Spectral_CertUnion
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.CertFamily
open scoped Matrix Matrix.Norms.L2Operator
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable (F : CertFamily V ι)
theorem solution (x y : Ones F.ind) :
    F.diagMat x y = if x = y then gram F.ind x x else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold F.diagMat; try unfold gram; try unfold F.ind; first | rfl | simp_all | ring | omega | grind | aesop)
