-- Prove2me | solution 1 for GlobalTheory.T.vector_extension_surjective_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:47.753244+00:00
-- url     : https://prove2.me/submissions/6985b402-eb2c-497c-a2e3-d7d97bb19deb

import Mathlib
import Definitions.hex_a3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveField
import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_4d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveFieldStatement
import Theorems.hex_ce.hex_66.Thm_GlobalTheory_PDivGroup_vecExtMap_surjective_of_omegaMap_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BarsottiTateDieudonne.WittModule → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G H : PDivGroup p K) (f : G ⟶ H), Function.Surjective (f.app 1) → Function.Bijective (omegaMap G H f) → Function.Surjective (vecExtMap f) := by
  first | exact @GlobalTheory.PDivGroup.vecExtMap_surjective_of_omegaMap_bijective | exact GlobalTheory.PDivGroup.vecExtMap_surjective_of_omegaMap_bijective | (intros; apply GlobalTheory.PDivGroup.vecExtMap_surjective_of_omegaMap_bijective <;> assumption)
end _root_.GlobalTheory.T
