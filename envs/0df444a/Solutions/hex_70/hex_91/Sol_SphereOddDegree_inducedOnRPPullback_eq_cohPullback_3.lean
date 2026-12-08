-- Prove2me | solution 3 for SphereOddDegree.inducedOnRPPullback_eq_cohPullback
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:41:23.454487+00:00
-- url     : https://prove2.me/submissions/d798cca8-159d-47b0-a4e2-b5e9005a5421

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (k : ℕ) :
    inducedOnRPPullback f hf k = cohPullback (TopCat.ofHom (inducedOnRP f hf)) k := by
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
  | (try unfold inducedOnRPPullback; try unfold cohPullback; try unfold TopCat.ofHom; first | rfl | omega | ring | norm_num | simp_all | grind)
