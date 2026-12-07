-- Prove2me | solution 2 for BSLambda.biadj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:56.872484+00:00
-- url     : https://prove2.me/submissions/8c9cffd1-7279-4806-994f-e84ba2cb9fba

module
public import Definitions.hex_7a.hex_b8.Def_LeanPool_BlockSpectralSensitivity_Defs_Spectral
public import Definitions.hex_83.hex_90.Def_LeanPool_BlockSpectralSensitivity_Spectral_SchurTest
public import Definitions.hex_fa.hex_08.Def_LeanPool_BlockSpectralSensitivity_Spectral_Bipartite
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open scoped Matrix Matrix.Norms.L2Operator
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V]
theorem solution (f : Input V → Bool) (x : Ones f) (z : Zeros f) :
    biadj f x z = if hammingDist x.1 z.1 = 1 then (1 : ℝ) else 0 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
