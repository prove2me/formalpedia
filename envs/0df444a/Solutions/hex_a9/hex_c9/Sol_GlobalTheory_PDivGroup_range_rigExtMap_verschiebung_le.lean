-- Prove2me | solution 1 for GlobalTheory.PDivGroup.range_rigExtMap_verschiebung_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:08:03.8582+00:00
-- url     : https://prove2.me/submissions/1b8cb3c8-1e85-464d-b7a1-096d15868465

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_23.hex_e8.Thm_GlobalTheory_PDivGroup_vecExtMap_verschiebung
import Theorems.hex_b2.hex_38.Thm_GlobalTheory_PDivGroup_exact_rigOfOmega_rigToExt
import Theorems.hex_a4.hex_d2.Thm_GlobalTheory_PDivGroup_rigToExt_rigExtMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (G)
namespace GlobalTheory.PDivGroup
theorem _root_.solution :
    LinearMap.range (rigExtMap (verschiebung h G)) ≤ LinearMap.range (frobTwist h G).rigOfOmega := by
  rintro _ ⟨x, rfl⟩
  refine ((frobTwist h G).exact_rigOfOmega_rigToExt _).1 ?_
  rw [rigToExt_rigExtMap, vecExtMap_verschiebung, LinearMap.zero_apply]
end GlobalTheory.PDivGroup
