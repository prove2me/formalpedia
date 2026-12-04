-- Prove2me | solution 1 for GlobalTheory.PDivGroup.verschiebung_comp_relFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:08:01.220321+00:00
-- url     : https://prove2.me/submissions/a7c5d373-d579-47fc-a397-a5e511149cc5

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_58.hex_4c.Thm_GlobalTheory_PDivGroup_prime_smul_id_app
import Theorems.hex_d0.hex_d2.Thm_GlobalTheory_PDivGroup_relFrob_app_verschiebung_app
import Theorems.hex_3a.hex_01.Thm_GlobalTheory_PDivGroup_frobProj_app_relFrob_app
import Theorems.hex_f8.hex_10.Thm_GlobalTheory_PDiv_SemiBialgHom_map_mulBy
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_PDiv_map_mulBy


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
namespace GlobalTheory.PDivGroup
theorem _root_.solution :
    verschiebung h G ≫ relFrob h G = (p : ℤ_[p]) • 𝟙 (frobTwist h G) :=
  frobTwist_hom_ext h fun n a => by
    rw [prime_smul_id_app, ← SemiBialgHom.map_mulBy, ← relFrob_app_verschiebung_app h,
      frobProj_app_relFrob_app, ← map_pow, ← relFrob_app_frobProj h]
    rfl
end GlobalTheory.PDivGroup
