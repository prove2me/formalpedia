-- Prove2me | solution 1 for GlobalTheory.IndField.blockMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:36:42.730231+00:00
-- url     : https://prove2.me/submissions/836f1ccf-102d-4608-8387-325f82469c3a

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_47.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionCompGeneralLinearGroupMapOfFie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil Matrix
open GlobalTheory GlobalTheory.IndField
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
variable {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.IndField
theorem _root_.solution (φ : R →+* S) (L : Levi R m) (a : α) :
    blockMap φ L a = GeneralLinearGroup.map φ (L a) := rfl
end GlobalTheory.IndField
