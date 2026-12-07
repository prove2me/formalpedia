-- Prove2me | solution 2 for QEC.Coding.HypergraphProduct.mem_firstCode_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:00.028049+00:00
-- url     : https://prove2.me/submissions/5b03291c-6678-4430-aafc-fd35e8cab4ca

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
    [Fintype rowOne] [DecidableEq rowOne]
    [Fintype colOne] [DecidableEq colOne]
    (D : Data F rowOne colOne rowTwo colTwo) (x : Word F colOne) :
    x ∈ (firstCode D).carrier ↔ Matrix.toLin' D.first x = 0 := by 
  exact Iff.rfl
