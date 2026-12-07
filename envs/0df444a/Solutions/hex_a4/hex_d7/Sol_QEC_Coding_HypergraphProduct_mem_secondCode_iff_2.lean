-- Prove2me | solution 2 for QEC.Coding.HypergraphProduct.mem_secondCode_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:00.407635+00:00
-- url     : https://prove2.me/submissions/b98331f4-60bd-4a6b-bc2d-eda3864abc55

import Definitions.hex_a8.hex_42.Def_QEC_Coding_HypergraphProduct_Core
import Definitions.hex_e0.hex_c2.Def_QEC_Coding_CSS_ParityChecks
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_ff.hex_5b.Def_QEC_Coding_HypergraphProduct_Parameters
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HypergraphProduct
universe u v
theorem solution
    {F : Type v} {rowOne colOne rowTwo colTwo : Type u}
    [Field F] [Fintype F]
    [Fintype rowTwo] [DecidableEq rowTwo]
    [Fintype colTwo] [DecidableEq colTwo]
    (D : Data F rowOne colOne rowTwo colTwo) (x : Word F colTwo) :
    x ∈ (secondCode D).carrier ↔ Matrix.toLin' D.second x = 0 := by 
  exact Iff.rfl
