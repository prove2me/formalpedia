-- Prove2me | solution 2 for BSLambda.CertFamily.diagMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:42.189311+00:00
-- url     : https://prove2.me/submissions/0a4b6c8f-f5cf-43ea-a064-a41c7555bf92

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
  rfl
