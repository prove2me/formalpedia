-- Prove2me | solution 1 for GL2QFT.Circuits.branchInputScalar_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T07:35:21.443613+00:00
-- url     : https://prove2.me/submissions/302900f6-e204-458b-afb2-b151a1dd1cc2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0f.hex_79.Thm_GL2QFT_Circuits_branchInputScalar_bits
import Theorems.hex_b6.hex_91.Thm_GL2QFT_Circuits_branchInputLiteral_select
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchInputOperands QAlgorithms
theorem solution :
    UniformlyImplementsOn (fun D => 2 < D.q) gammaFqCode beforeLog (fun _ => 1) := by
  convert branchInputLiteral_select using 1
  funext D p
  unfold beforeLog appendCode
  dsimp only
  rw [branchInputScalar_bits D p.2]
