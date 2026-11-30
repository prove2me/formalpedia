-- Prove2me | solution 1 for GaussianTensorExecution.inverse_forward_leaf_canonical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.80903+00:00
-- url     : https://prove2.me/submissions/6a415445-e9db-4cfd-af99-fcdce2a74418

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Definitions.hex_91.hex_85.Def_GaussianTensorExecution
import Theorems.hex_ac.hex_49.Thm_GaussianTensorExecution_inverse_forward_leaf_sameValue
import Theorems.hex_57.hex_c7.Thm_GaussianSynthesis_normalize_congr


set_option autoImplicit true
open GaussianTensorExecution
open GaussianParity GaussianSynthesis
namespace GaussianTensorExecution
theorem _root_.solution (n e : Nat) (z : Cube n) (p : Path n) :
    normalize ⟨get n (inverse n (forward n z)) p,e+2*n⟩ = normalize ⟨get n z p,e⟩ :=
  normalize_congr (inverse_forward_leaf_sameValue n e z p)
end GaussianTensorExecution
