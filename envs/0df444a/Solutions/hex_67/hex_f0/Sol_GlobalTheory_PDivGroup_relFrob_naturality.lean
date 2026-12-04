-- Prove2me | solution 1 for GlobalTheory.PDivGroup.relFrob_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:14:40.409517+00:00
-- url     : https://prove2.me/submissions/fc415876-5b85-4d0a-8e11-6270725dcfe2

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega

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
variable (h' : (p : S) = 0) {σ : R →+* S} {G' : PDivGroup p S} (s : SemiHom σ G' G)
variable {H : PDivGroup p R}
namespace GlobalTheory.PDivGroup
theorem _root_.solution (f : G ⟶ H) : f ≫ relFrob h H = relFrob h G ≫ frobTwistMap h f :=
  frobTwist_hom_ext h fun n a => by
    change f.app n ((relFrob h H).app n _) = (relFrob h G).app n ((frobTwistMap h f).app n _)
    rw [frobTwistMap_app_frobProj, relFrob_app_frobProj, relFrob_app_frobProj, map_pow]
end GlobalTheory.PDivGroup
