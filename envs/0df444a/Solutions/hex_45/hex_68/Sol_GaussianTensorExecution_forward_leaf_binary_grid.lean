-- Prove2me | solution 1 for GaussianTensorExecution.forward_leaf_binary_grid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.80903+00:00
-- url     : https://prove2.me/submissions/9ce25399-59aa-409a-af0a-c2534929812d

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Definitions.hex_91.hex_85.Def_GaussianTensorExecution
import Theorems.hex_ee.hex_11.Thm_GaussianTensorExecution_repeatPi_eq_piIter
import Theorems.hex_27.hex_2b.Thm_GaussianParity_binary_grid_conversion


set_option autoImplicit true
open GaussianTensorExecution
open GaussianParity GaussianSynthesis
namespace GaussianTensorExecution
theorem _root_.solution (n e : Nat) (z : Cube n) (p : Path n) :
    ∃ w : GInt, piIter (e+n) w = scale ((2 : Int)^((e+n+1)/2)) (get n (forward n z) p) := by
  rcases binary_grid_conversion (e+n) (get n (forward n z) p) with ⟨w,hw⟩
  exact ⟨w,by simpa only [repeatPi_eq_piIter] using hw⟩
end GaussianTensorExecution
