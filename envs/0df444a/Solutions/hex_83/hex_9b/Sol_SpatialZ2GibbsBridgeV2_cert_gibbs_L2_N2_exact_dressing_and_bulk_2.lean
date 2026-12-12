-- Prove2me | solution 2 for SpatialZ2GibbsBridgeV2.cert_gibbs_L2_N2_exact_dressing_and_bulk
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:58:21.161831+00:00
-- url     : https://prove2.me/submissions/59df2a18-0800-42fd-84b5-f005bf02085f

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution :
    let s : Nat → Int := fun i => if i = 0 || i = 3 then 2 else 1
    let K : Nat → Nat → Int := fun i j =>
      if i = j then 9 else if (i = 0 && j = 3) || (i = 3 && j = 0) || (i = 1 && j = 2) || (i = 2 && j = 1) then 1 else 3
    let A : Nat → Int := fun i => if i < 2 then 1 else -1
    let B : Nat → Int := fun i => if i = 0 || i = 3 then 2 else -1
    let phiL : Nat → Int := s
    gibbsPathSum 4 s K 2 A B =
      dot 4 (matPowVec 4 (dressedKernel s K) 2 (mulVec s A)) (mulVec s B) ∧
    bulkPathSum 4 (dressedKernel s K) 1 1 0 A B phiL phiL =
      dot 4 (matPowVec 4 (dressedKernel s K) 1 phiL)
        (mulVec A (matPowVec 4 (dressedKernel s K) 1 (mulVec B (matPowVec 4 (dressedKernel s K) 0 phiL)))) ∧
    bulkPathSum 4 (dressedKernel s K) 0 1 1 A B phiL phiL =
      dot 4 (matPowVec 4 (dressedKernel s K) 0 phiL)
        (mulVec A (matPowVec 4 (dressedKernel s K) 1 (mulVec B (matPowVec 4 (dressedKernel s K) 1 phiL)))) := by
  decide
