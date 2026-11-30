-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.isDerOn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:22.144194+00:00
-- url     : https://prove2.me/submissions/58430095-49f5-4d8c-8ecd-9dfa6c9b434b

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution {B C : Subalgebra A S} (h : B ≤ C) {D : S → M} (hD : IsDerOn C D) :
    IsDerOn B D :=
  ⟨fun x hx y hy => hD.add x (h hx) y (h hy), fun x hx y hy => hD.mul x (h hx) y (h hy), hD.alg⟩
end GlobalTheory.AlmostEt.Inhab
