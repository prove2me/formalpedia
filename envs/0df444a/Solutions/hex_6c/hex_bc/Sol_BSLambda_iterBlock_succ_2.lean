-- Prove2me | solution 2 for BSLambda.iterBlock_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:31:23.78511+00:00
-- url     : https://prove2.me/submissions/1bb7fdb4-e4cf-45da-8361-3aece1fad9b3

module
public import Definitions.hex_6b.hex_37.Def_LeanPool_BlockSpectralSensitivity_Defs_Sensitivity
public import Definitions.hex_77.hex_9a.Def_LeanPool_BlockSpectralSensitivity_Composition
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open Function
universe u
theorem solution {V ι : Type*} [DecidableEq V] (blk : ι → Finset V) (m : ℕ)
    (t : IterCoord ι (m + 1)) : iterBlock blk (m + 1) t = blk t.1 ×ˢ iterBlock blk m t.2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
