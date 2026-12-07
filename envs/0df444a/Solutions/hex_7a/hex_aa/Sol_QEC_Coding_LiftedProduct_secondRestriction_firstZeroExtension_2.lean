-- Prove2me | solution 2 for QEC.Coding.LiftedProduct.secondRestriction_firstZeroExtension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:30:02.478677+00:00
-- url     : https://prove2.me/submissions/ccb7cbc6-b73e-427d-bf51-864c7c4ea60d

import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.LiftedProduct
universe u v
theorem solution
    {F G aRow aCol bRow bCol : Type*} [Semiring F]
    (D : Data F G aRow aCol bRow bCol) :
    (secondRestriction D).comp (firstZeroExtension D) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
