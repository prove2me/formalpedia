-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Link.antisymPerturbation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:54:58.006664+00:00
-- url     : https://prove2.me/submissions/c87fcbf1-a023-41e5-83e9-d3d31a7e1b13

import Mathlib
import Definitions.hex_39.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PAntisymPerturbation
import Definitions.hex_ee.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PAntisymStability
import Definitions.hex_59.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PAntisymDivisible
import Definitions.hex_3f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AntisymmetricPerturbationHolds
import Theorems.hex_6e.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_AntisymDivisible_proof_269581f951aa
import Theorems.hex_9a.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_AntisymPerturbation_proof_b0164a6000c1
import Theorems.hex_dc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_AntisymStability_proof_fff293b9fb01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Link
namespace GlobalTheory.CompanionTheory.Ar.Link
theorem _root_.solution : GroundTheory.Heights₂.Heights.AntisymPerturbation.Statement :=
  @GroundTheory.Heights₂.Heights.AntisymPerturbation.proof
    (@GroundTheory.Heights₂.Heights.AntisymStability.proof GroundTheory.Heights₂.Heights.AntisymDivisible.proof)
end GlobalTheory.CompanionTheory.Ar.Link
