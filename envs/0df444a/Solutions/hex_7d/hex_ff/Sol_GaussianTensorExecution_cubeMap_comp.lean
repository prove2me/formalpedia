-- Prove2me | solution 1 for GaussianTensorExecution.cubeMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.667798+00:00
-- url     : https://prove2.me/submissions/27bed288-15f1-4348-84b8-7f8755d1dafd

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Definitions.hex_91.hex_85.Def_GaussianTensorExecution
import Theorems.hex_5a.hex_76.Thm_GaussianParity_GInt_ext


set_option autoImplicit true
open GaussianTensorExecution
open GaussianParity GaussianSynthesis
namespace GaussianTensorExecution
theorem _root_.solution (n : Nat) (f g : GInt → GInt) (z : Cube n) :
    cubeMap f n (cubeMap g n z) = cubeMap (fun u => f (g u)) n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · exact ih z.1
    · exact ih z.2
end GaussianTensorExecution
