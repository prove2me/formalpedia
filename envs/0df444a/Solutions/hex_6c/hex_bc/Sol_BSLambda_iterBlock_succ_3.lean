-- Prove2me | solution 3 for BSLambda.iterBlock_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:50.289311+00:00
-- url     : https://prove2.me/submissions/f27528ca-cc94-49b0-a436-3659dea342dd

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold iterBlock; try unfold blk; first | rfl | omega | ring | norm_num | simp_all | grind)
