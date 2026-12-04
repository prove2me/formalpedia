-- Prove2me | solution 1 for GlobalTheory.PDivGroup.verschiebung_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:47:40.963209+00:00
-- url     : https://prove2.me/submissions/bf65e4b7-e8ea-4815-ac47-d34996b22658

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_PDivGroup_relFrob_comp_verschiebung
import Theorems.hex_ee.hex_45.Thm_GlobalTheory_PDivGroup_epi_relFrob
import Theorems.hex_67.hex_f0.Thm_GlobalTheory_PDivGroup_relFrob_naturality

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
theorem _root_.solution (f : G ⟶ H) :
    frobTwistMap h f ≫ verschiebung h H = verschiebung h G ≫ f := by
  haveI := epi_relFrob h (G := G)
  rw [← cancel_epi (relFrob h G), ← Category.assoc, ← relFrob_naturality, Category.assoc,
    ← Category.assoc (relFrob h G), relFrob_comp_verschiebung, relFrob_comp_verschiebung,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
end GlobalTheory.PDivGroup
