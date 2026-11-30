-- Prove2me | solution 1 for GlobalTheory.EtC.GmPhiNat.pull_spMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:51:33.882516+00:00
-- url     : https://prove2.me/submissions/adb45764-c4cb-404f-af16-9a089215b947

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Theorems.hex_f1.hex_48.Thm_GlobalTheory_EtC_GmPhiNat_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.GmPhiNat
namespace GlobalTheory.EtC.GmPhiNat
theorem _root_.solution (q : ℕ) {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) (n i : ℤ)
    (x : Ht q (sp A) n i) : pull _ (spMap (g.comp f)) _ n x = pull _ (spMap g) _ n (pull _ (spMap f) _ n x) := by
  rw [spMap_comp, pull_comp]
end GlobalTheory.EtC.GmPhiNat
