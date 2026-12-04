-- Prove2me | solution 1 for GlobalTheory.PDivGroup.eq_verschiebung_of_comp_relFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:47:36.609268+00:00
-- url     : https://prove2.me/submissions/a018d858-124b-42e9-88fc-d12a9d5c5a2f

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_PDivGroup_verschiebung_comp_relFrob
import Theorems.hex_f9.hex_f0.Thm_GlobalTheory_PDivGroup_mono_relFrob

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
namespace GlobalTheory.PDivGroup
theorem _root_.solution {v : frobTwist h G ⟶ G}
    (e : v ≫ relFrob h G = (p : ℤ_[p]) • 𝟙 _) : v = verschiebung h G :=
  haveI := mono_relFrob h (G := G)
  (cancel_mono _).1 (e.trans (verschiebung_comp_relFrob h G).symm)
end GlobalTheory.PDivGroup
